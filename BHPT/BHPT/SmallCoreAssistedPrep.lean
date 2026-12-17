module
public import BHPT.SmallCoreAssistedMandatory

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree} {H A : Graph w} {old : List (Fin T.order)}
variable (P : PartialEmbedding T.graph H old)

theorem zero_usage {α β : Type} [DecidableEq α] (L : List (α×β)) (x : α)
    (h : ∀ a∈L,a.1≠x) : usage L x=0 := by
  unfold usage
  have e : L.filter (fun z => decide (z.1=x))=[] := List.eq_nil_iff_forall_not_mem.mpr
    (fun a hm => h a (List.mem_filter.mp hm).1 (of_decide_eq_true (List.mem_filter.mp hm).2))
  rw [e]
  rfl

/-- Obtain the paper's bad and mandatory seed receipts from real guards,
remaining original leaf stock, and a deterministic singleton-neighbor
budget at every compulsory center. Only the draw/placement process
that provided the adjacency and numeric bounds is upstream. -/
theorem prepare_seed (g₀ g₁ : Fin T.order) (different : g₀≠g₁)
    (g₀old : g₀∈old) (g₁old : g₁∈old)
    (bad : List (Test (Fin w))) (C : List (Fin T.order)) (Cnd : C.Nodup) (Csub : C⊆old)
    (offers : Fin T.order→List (Fin w)) (offND : ∀ u∈C,(offers u).Nodup)
    (room : ∀ u∈C,C.length+(bad.flatMap Test.heads).length≤(offers u).length)
    (edge : ∀ u∈C,∀ y∈offers u,A.Adj (P.image u) y)
    (noOld : ∀ u∈C,∀ y∈offers u,y∉old.map P.image)
    (badOld : ∀ y∈bad.flatMap Test.heads,y∉old.map P.image)
    (badND : (bad.flatMap Test.heads).Nodup)
    (safe : ∀ s∈bad,match s with
      | .single y => A.Adj (P.image g₀) y ∨ A.Adj (P.image g₁) y
      | .pair y z => A.Adj (P.image g₀) y ∧ A.Adj (P.image g₁) z)
    (cap : Fin T.order→Nat)
    (supply : ∀ u, (if u=g₀ ∨ u=g₁ then bad.length else 0)+(if u∈C then 1 else 0)≤
      (siteTickets T old cap u).length) :
    ∃ seed : List (Payment T w), ∃ forced : List (Fin T.order×Fin w),
      forced.map Prod.fst=C ∧
      seed.map Prod.snd=forced.map Prod.snd++bad.flatMap Test.heads ∧
      (seed.map Prod.snd).Nodup ∧ (seed.map Prod.fst).Nodup ∧
      (∀ r∈seed,legalSpoke (A:=A) P r) ∧
      (∀ r∈forced,r.2∈offers r.1) ∧
      C.map P.image ⊆ seed.map (fun r => P.image r.1.1) := by
  obtain ⟨B,bHeads,bLegal,bCap⟩ := bad_forced P g₀ g₁ different bad safe
  obtain ⟨D,dOwner,dHeadND,dLegal⟩ := force_centers P C offers offND
    (bad.flatMap Test.heads) badND room edge
  have dCount (u : Fin T.order) : usage D u≤if u∈C then 1 else 0 := by
    by_cases h : u∈C
    · rw [ite_eq_left h]
      exact usage_ones D (dOwner.symm ▸ Cnd) u
    · rw [ite_eq_right h]
      exact Nat.le_of_eq (zero_usage D u (fun a am eq =>
        h (dOwner ▸ List.mem_map.mpr ⟨a,am,eq⟩)))
  have bCount (u : Fin T.order) : usage B u≤if u=g₀ ∨ u=g₁ then bad.length else 0 := by
    by_cases h : u=g₀ ∨ u=g₁
    · rw [ite_eq_left h]
      exact bCap u
    · rw [ite_eq_right h]
      exact Nat.le_of_eq (zero_usage B u (fun a am eq => h (eq ▸ (bLegal a am).1)))
  have stk (u : Fin T.order) : usage (D++B) u≤(siteTickets T old cap u).length := by
    rw [usage_add]
    exact Nat.le_trans (Nat.add_le_add (dCount u) (bCount u)) (by simpa [Nat.add_comm] using supply u)
  have ld (a : Fin T.order×Fin w) (am : a∈D++B) :
      a.1∈old ∧ a.2∉old.map P.image ∧ A.Adj (P.image a.1) a.2 := by
    rcases List.mem_append.mp am with md|mb
    · have mc : a.1∈C := dOwner ▸ List.mem_map.mpr ⟨a,md,rfl⟩
      exact ⟨Csub mc,noOld a.1 mc a.2 (dLegal a md).1,(dLegal a md).2⟩
    · have mb' : a.2∈bad.flatMap Test.heads := bHeads ▸ List.mem_map.mpr ⟨a,mb,rfl⟩
      have g := bLegal a mb
      exact ⟨g.1.elim (fun e => e.symm ▸ g₀old) (fun e => e.symm ▸ g₁old),
        badOld _ mb',g.2⟩
  obtain ⟨S,targets,tnd,graft⟩ := build_seed P cap (D++B) stk ld
  have heads : S.map Prod.snd=D.map Prod.snd++bad.flatMap Test.heads := by
    have p := congrArg (List.map Prod.snd) targets
    simpa only [List.map_map,Function.comp_def,List.map_append,bHeads] using p
  refine ⟨S,D,dOwner,heads,heads.symm ▸ dHeadND,tnd,graft,fun r h => (dLegal r h).1,?_⟩
  intro x hx
  obtain ⟨a,am,ax⟩ := List.mem_map.mp hx
  have f : a∈D.map Prod.fst := dOwner.symm ▸ am
  obtain ⟨r,rm,re⟩ := List.mem_map.mp f
  have pre : r∈S.map (fun r => (r.1.1,r.2)) := targets.symm ▸ List.mem_append_left B rm
  obtain ⟨s,sm,se⟩ := List.mem_map.mp pre
  exact List.mem_map.mpr ⟨s,sm,(congrArg P.image ((congrArg Prod.fst se).trans re)).trans ax⟩

end BHPT.SmallCore.Assisted
