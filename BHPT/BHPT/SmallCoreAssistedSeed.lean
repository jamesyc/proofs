module
public import BHPT.SmallCoreAssistedSystem

@[expose] public section

namespace BHPT.SmallCore.Assisted

def usage {α β : Type} [DecidableEq α] (L : List (α×β)) (u : α) : Nat :=
  (L.filter (fun z => decide (z.1=u))).length

theorem usage_add {α β : Type} [DecidableEq α] (L M : List (α×β)) (u : α) :
    usage (L++M) u=usage L u+usage M u := by simp [usage,List.filter_append]

theorem usage_cons {α β : Type} [DecidableEq α] (z : α×β) (L : List (α×β)) (u : α) :
    usage (z::L) u=usage L u+(if z.1=u then 1 else 0) := by
  by_cases h : z.1=u <;> simp [usage,h,Nat.add_comm]

/-- Realize forced guard/non-isolation assignments with genuine
withheld tips. Counts concern each actual original center, not just
pooled capacities. -/
theorem choose_seed_tickets {T : Tree} {old : List (Fin T.order)} (cap : Fin T.order→Nat)
    (targets : List (Fin T.order×Fin w)) (used : List (Fin T.order×Fin T.order))
    (usedND : used.Nodup)
    (supply : ∀ u,usage targets u+usage used u≤(siteTickets T old cap u).length) :
    ∃ fresh : List (Payment T w),
      fresh.map (fun p => (p.1.1,p.2))=targets ∧
      (fresh.map Prod.fst++used).Nodup ∧
      ∀ p∈fresh,p.1∈siteTickets T old cap p.1.1 := by
  induction targets generalizing used with
  | nil => exact ⟨[],rfl,by simpa using usedND,by simp⟩
  | cons t L ih =>
    let A := siteTickets T old cap t.1
    let B := used.filter (fun y => decide (y.1=t.1))
    have an : A.Nodup := by
      let S := (freeTips T old t.1).take (cap t.1)
      have sn : S.Nodup := ((withheld_distinct T.graph t.1).filter _).take
      exact List.Pairwise.map _ (fun a b ne e => ne (congrArg Prod.snd e)) sn
    have money := supply t.1
    rw [usage_cons,ite_eq_left rfl] at money
    have more : B.length<A.length := by
      change usage used t.1<(siteTickets T old cap t.1).length
      omega
    obtain ⟨z,zm,avoid⟩ := remaining_ticket A B an more
    have owner := (site_ticket_spec zm).1
    have zFree : z∉used := fun rest => avoid (List.mem_filter.mpr ⟨rest,decide_eq_true owner⟩)
    have fee (a : Fin T.order) : usage L a+usage (z::used) a≤(siteTickets T old cap a).length := by
      have now := supply a
      rw [usage_cons,owner]
      rw [usage_cons] at now
      omega
    obtain ⟨out,heads,disj,were⟩ := ih (z::used) (List.nodup_cons.mpr ⟨zFree,usedND⟩) fee
    let pay : Payment T w := (z,t.2)
    refine ⟨pay::out,?_ ,?_,?_⟩
    · simp [pay,owner,heads]
    · simp only [List.map_cons]
      have sw := (List.perm_append_comm (l₁:=[z]) (l₂:=out.map Prod.fst)).append_right used
      exact sw.nodup_iff.mpr (by simpa only [List.append_assoc,List.singleton_append] using disj)
    · intro a aa
      rcases List.mem_cons.mp aa with rfl | rest
      · change z∈siteTickets T old cap z.1
        exact owner.symm ▸ zm
      · exact were a rest

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

/-- Construct the seed payment list itself from forced heads and actual
original-tip stock; no assumed abstract payment certificate. -/
theorem build_seed (cap : Fin T.order→Nat) (targets : List (Fin T.order×Fin w))
    (entitled : ∀ u,usage targets u≤(siteTickets T old cap u).length)
    (site : ∀ a∈targets,a.1∈old ∧ a.2∉old.map P.image ∧ A.Adj (P.image a.1) a.2) :
    ∃ seed : List (Payment T w), seed.map (fun r => (r.1.1,r.2))=targets ∧
      (seed.map Prod.fst).Nodup ∧ (∀ r∈seed,legalSpoke (A:=A) P r) := by
  obtain ⟨seed,exactTargets,nd,stock⟩ := choose_seed_tickets (T:=T) (old:=old) cap targets
    [] List.nodup_nil (by simpa [usage])
  refine ⟨seed,exactTargets,by simpa using nd,?_⟩
  intro r rm
  have eq := site_ticket_spec (stock r rm)
  have tm : (r.1.1,r.2)∈targets := exactTargets ▸ List.mem_map.mpr ⟨r,rm,rfl⟩
  have h := site _ tm
  exact ⟨h.1,eq.2.1,eq.2.2,h.2.1,h.2.2⟩

/-- Choose a guard for each bad single and use both distinct guards for
each bad pair. At most one request per test is charged to either fixed
guard, even when their site degrees differ. -/
theorem bad_forced (left right : Fin T.order) (diff : left≠right)
    (L : List (Test (Fin w)))
    (safe : ∀ s∈L,match s with
      | .single y => A.Adj (P.image left) y ∨ A.Adj (P.image right) y
      | .pair y z => A.Adj (P.image left) y ∧ A.Adj (P.image right) z) :
    ∃ targets : List (Fin T.order×Fin w),
      targets.map Prod.snd=L.flatMap Test.heads ∧
      (∀ r∈targets,(r.1=left ∨ r.1=right) ∧ A.Adj (P.image r.1) r.2) ∧
      ∀ u,usage targets u≤L.length := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,by simp [usage]⟩
  | cons t L ih =>
    obtain ⟨out,head,ok,cnt⟩ := ih (fun s sm => safe s (List.mem_cons_of_mem _ sm))
    have first := safe t List.mem_cons_self
    have add (u : Fin T.order) (y : Fin w) (mu : u=left ∨ u=right)
        (a : A.Adj (P.image u) y) : ∀ r∈(u,y)::out,
        (r.1=left ∨ r.1=right) ∧ A.Adj (P.image r.1) r.2 :=
      fun r rm => (List.mem_cons.mp rm).elim (fun eq => eq.symm ▸ ⟨mu,a⟩) (ok r)
    cases t with
    | single y =>
      rcases first with a|b
      · refine ⟨(left,y)::out,by simp [head,Test.heads],add left y (.inl rfl) a,?_⟩
        intro x
        rw [usage_cons]
        have e := cnt x
        split <;> simp <;> omega
      · refine ⟨(right,y)::out,by simp [head,Test.heads],add right y (.inr rfl) b,?_⟩
        intro x
        rw [usage_cons]
        have e := cnt x
        split <;> simp <;> omega
    | pair y z =>
      refine ⟨(left,y)::(right,z)::out,by simp [head,Test.heads],?_,?_⟩
      · intro r rm
        rcases List.mem_cons.mp rm with rfl | back
        · exact ⟨.inl rfl,first.1⟩
        · exact add right z (.inr rfl) first.2 r back
      · intro u
        rw [usage_cons,usage_cons]
        have e := cnt u
        by_cases a : left=u
        · have b : right≠u := fun eq => diff (a.trans eq.symm)
          simp [a,b] at *
          omega
        · simp [a]
          split <;> omega

end BHPT.SmallCore.Assisted
