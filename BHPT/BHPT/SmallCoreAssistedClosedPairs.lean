module
public import BHPT.SmallCoreAssistedPairReceipts

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Retain the common-neighbor information after writing a paper test's
individual heads. It is needed at the next guest, not only at payment. -/
def fullyCompatible (ok : α→β→Prop) (s : Test β) (t : α) (_ : β) : Prop :=
  ∀ y∈s.heads,ok t y

open Classical in
theorem common_full [DecidableEq α] (bank : List α) (ok : α→β→Prop) (s : Test β) :
    common bank (fullyCompatible ok s) s=common bank ok s := by
  unfold common
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro all
    cases s with
    | single a => exact all a List.mem_cons_self
    | pair a b => exact all a List.mem_cons_self
  · exact fun h _ _ => h

theorem choose_test_full [DecidableEq α] [DecidableEq γ] (stock used : List α)
    (center : α→γ) (ok : α→β→Prop) (s : Test β) (n : Nat)
    (nd : stock.Nodup) (ud : used.Nodup) (room : used.length+s.heads.length≤n)
    (rich : 3*n≤(common stock ok s).length)
    (cap : ∀ c,(stock.filter (fun t => decide (center t=c))).length≤n/1000) :
    ∃ r : List (α×β),paysTest center (fullyCompatible ok s) stock s r∧
      (r.map Prod.fst++used).Nodup := by
  have rich' : 3*n≤(common stock (fullyCompatible ok s) s).length := by
    rwa [common_full]
  obtain ⟨L,h,ndx,edges,more⟩ :=
    choose_test stock used center (fullyCompatible ok s) s n nd room rich' cap
  refine ⟨L,⟨h,edges,?_⟩,ndx.mpr ud⟩
  cases s <;> exact more

inductive PaidCommon (center : α→γ) (ok : α→β→Prop) (stock : List α) :
    List (Test β)→List (List (α×β))→Prop
  | nil : PaidCommon center ok stock [] []
  | cons {s R l L} : paysTest center (fullyCompatible ok s) stock s l→PaidCommon center ok stock R L→
      PaidCommon center ok stock (s::R) (l::L)

namespace PaidCommon

variable {center : α→γ} {ok : α→β→Prop} {stock : List α} {tests : List (Test β)}
  {R : List (List (α×β))}

theorem forget (D : PaidCommon center ok stock tests R) : PaidTests center ok stock tests R := by
  induction D with
  | nil => exact .nil
  | cons q _ ih =>
    refine .cons ⟨q.1,?_,q.2.2⟩ ih
    intro d dm
    have x := q.2.1 d dm
    have listed : d.2∈_ := List.mem_map.mpr ⟨d,dm,rfl⟩
    exact ⟨x.1,x.2 d.2 (q.1 ▸ listed)⟩

theorem retain (D : PaidCommon center ok stock tests R) (s : Test β) (sm : s∈tests) :
    ∃ r∈R,paysTest center (fullyCompatible ok s) stock s r := by
  induction D with
  | nil => exact False.elim (List.not_mem_nil sm)
  | cons q _ ih =>
    rcases List.mem_cons.mp sm with eq|more
    · subst s
      exact ⟨_,List.mem_cons_self,q⟩
    · obtain ⟨r,rm,cert⟩ := ih more
      exact ⟨r,List.mem_cons_of_mem _ rm,cert⟩

end PaidCommon

theorem good_tests_full [DecidableEq α] [DecidableEq γ]
    (stock used : List α) (center : α→γ) (ok : α→β→Prop) (tests : List (Test β))
    (q : Nat) (stockND : stock.Nodup) (usedND : used.Nodup)
    (room : used.length+(tests.flatMap Test.heads).length≤q)
    (rich : ∀ s∈tests,3*q≤(common stock ok s).length)
    (cap : ∀ c,(stock.filter (fun a => decide (center a=c))).length≤q/1000) :
    ∃ R,PaidCommon center ok stock tests R∧(R.flatten.map Prod.fst++used).Nodup := by
  induction tests generalizing used with
  | nil => exact ⟨[],.nil,usedND⟩
  | cons s A ih =>
    have size : used.length+s.heads.length≤q := by
      simp only [List.flatMap_cons,List.length_append] at room
      omega
    obtain ⟨X,hx,nd⟩ := choose_test_full stock used center ok s q stockND usedND size
      (rich s List.mem_cons_self) cap
    have xSize := congrArg List.length hx.1
    simp only [List.length_map] at xSize
    obtain ⟨Y,pay,yND⟩ := ih (X.map Prod.fst++used) nd (by
      simp only [List.length_append,List.length_map,List.flatMap_cons] at room ⊢
      omega) (fun s h => rich s (List.mem_cons_of_mem _ h))
    refine ⟨X::Y,.cons hx pay,?_⟩
    simp only [List.flatten_cons,List.map_append]
    have perm := (List.perm_append_comm (l₁:=X.map Prod.fst)
      (l₂:=Y.flatten.map Prod.fst)).append_right used
    exact perm.nodup_iff.mpr (by simpa only [List.append_assoc] using yND)

theorem actual_good_pair {T : Tree} {H B : Graph w} {old : List (Fin T.order)}
    (P : PartialEmbedding T.graph H old) (E : DirectedSystem w) (no : noLoops E)
    (paid : List (Edge w)) (known : orientedDebit E no⊆paid) (bank : List (Fin T.order×Fin T.order))
    (tests : List (Test (Fin w))) (rows : List (List (Payment T w))) (seed : List (Payment T w))
    (all : PaidCommon Prod.fst (fun t y => (debitForest B paid).Adj (P.image t.1) y) bank tests rows)
    {a b : Fin w} (ab : a≠b) (live : Test.pair a b∈tests) (oldCenters : ∀ r∈rows.flatten,r.1.1∈old) :
    Nonempty (PairReceipt E (directed P (seed++rows.flatten)) a b) := by
  obtain ⟨r,rm,p⟩ := all.retain (.pair a b) live
  have sub : r⊆rows.flatten := fun y ym => List.mem_flatten_of_mem rm ym
  have upgrade : paysTest Prod.fst
      (fun t y => (debitForest B paid).Adj (P.image t.1) y ∧
        ∀ z∈[a,b],(debitForest B paid).Adj (P.image t.1) z)
      bank (.pair a b) r := by
    refine ⟨p.1,?_,p.2.2⟩
    intro x xm
    have v := p.2.1 x xm
    have h : x.2∈(Test.pair a b).heads := p.1 ▸ List.mem_map.mpr ⟨x,xm,rfl⟩
    exact ⟨v.1,v.2 _ h,v.2⟩
  exact pair_receipt_good P E no paid known r bank (seed++rows.flatten) a b ab upgrade
    (fun _ h => List.mem_append_right _ (sub h)) (fun x h => oldCenters x (sub h))

end BHPT.SmallCore.Assisted
