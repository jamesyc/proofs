module
public import BHPT.SmallCoreAssistedNativePeelInput
public import BHPT.SmallCoreAssistedSmallInstance

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- A fixed actual within-block debit touching a rest donor belongs to
that donor's unique original home block. Hence projecting off-palette
debits cannot leave an unaccounted edge inside the local proof. -/
theorem internal_at_rest {e : Edge (m+1+p)} (h : e∈Z.internalDebits)
    (lo : e.low∈Z.restLabels) : e∈homeDebits Z.restBlocks := by
  have key : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
    have l : e.low.val≤e.high.val := Nat.le_of_lt e.property
    rw [Orientation.name,ite_eq_left l]
    exact List.mem_map.mpr ⟨e,h,rfl⟩
  obtain ⟨B,bm,u,um,v,vm,eu,ev⟩ := Z.internal_support (Z.hit_internal_name key)
  obtain ⟨a,am,ea⟩ := List.mem_map.mp lo
  obtain ⟨J,jm,aj⟩ := List.mem_flatten.mp am
  have jDonor : J∈Z.chosen.donors := Z.bank.split.mem_iff.mp
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ jm)))
  have jSelected : J∈Z.selected := List.mem_append_left _ jDonor
  have ua : u=a := Fin.ext (congrArg (fun x : Fin (m+1+p) => x.val) (eu.trans ea.symm))
  subst a
  have eq : B=J := row_unique Z.selected_flat_nd bm jSelected um aj
  subst J
  apply List.mem_flatMap.mpr
  refine ⟨B.map (activeHost p),List.mem_map.mpr ⟨B,jm,rfl⟩,clique_iff_onPanel.mpr ?_⟩
  exact ⟨List.mem_map.mpr ⟨u,um,eu⟩,List.mem_map.mpr ⟨v,vm,ev⟩⟩

/-- The exact earlier host charges partition into inherited donor homes
and off-palette payments. This is applied to the original Layout's
maximal peel, so no arbitrary extra donor receipts are postulated. -/
theorem peeled_projected_stock {A : Fin (m+1+p)→Tree} {C : List (Fin (m+1+p))}
    {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun A Z.exceptionPassive Z.exceptionActive C D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (tinyW : width n R≤Z.restLabels.length/1000) :
    ∃ core ignored : List (Edge (m+1+p)),
      (Z.internalDebits++E).Perm (ignored++core) ∧ core.Nodup ∧
      (∀ e∈core,onPanel Z.restLabels e) ∧
      (∀ e∈ignored,¬onPanel ((Z.exceptionPassive++C)++Z.restLabels) e) ∧
      core.length≤Z.restLabels.length*(Z.restLabels.length/1000) ∧
      ∀ x,(targetsInto core Z.restLabels x).length≤width n R := by
  classical
  let W := Z.restLabels
  let Q := Z.exceptionPassive++C
  let P := Z.exceptionActive++Z.exceptionPassive
  let E₀ := Z.internalDebits++E
  let good := fun e : Edge (m+1+p) => decide (onPanel W e)
  let core := E₀.filter good
  let ignored := E₀.filter (fun e => !good e)
  have sep : ∀ x∈W,x∉P := by
    intro x hx xp
    exact (List.nodup_append.mp Z.exception_separate).2.2 x xp x hx rfl
  have qSub : Q⊆P := fun _ h => (List.mem_append.mp h).elim (List.mem_append_right _)
    (fun a => List.mem_append_left _ (peel.remain a))
  have Pnd : P.Nodup := (List.nodup_append.mp Z.exception_separate).1
  have available : ∀ e∈E₀,onPanel (Q++W) e→e∈homeDebits Z.restBlocks := by
    intro e h on
    rcases List.mem_append.mp h with internal|paid
    · have eQ (x : Fin (m+1+p)) (hx : x∈Q) : x∈Z.exceptionalLabels := qSub hx
      have key : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
        have l : e.low.val≤e.high.val := Nat.le_of_lt e.property
        rw [Orientation.name,ite_eq_left l]
        exact List.mem_map.mpr ⟨e,internal,rfl⟩
      have lo := (List.mem_append.mp on.1).resolve_left (fun h =>
        Z.exceptional_no_internal (eQ _ h) (by
          have symm := Orientation.name_swap (e.high,e.low)
          exact Z.hit_internal_name (symm ▸ key)))
      exact Z.internal_at_rest internal lo
    · have bill := (peel.debit_spec Pnd e).mp (edges.mem_iff.mp paid)
      have ends : onPanel Q e := ⟨(List.mem_append.mp on.1).resolve_right
        (fun r => sep _ r bill.1),(List.mem_append.mp on.2).resolve_right (fun r => sep _ r bill.2.1)⟩
      exact False.elim (bill.2.2 ⟨(List.mem_append.mp ends.1).elim (List.mem_append_right _)
        (List.mem_append_left _),(List.mem_append.mp ends.2).elim (List.mem_append_right _)
        (List.mem_append_left _)⟩)
  have coreFit (e : Edge (m+1+p)) (h : e∈core) : onPanel W e :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have sub : core⊆homeDebits Z.restBlocks := fun e h =>
    available e (List.mem_filter.mp h).1 ⟨List.mem_append_right _ (coreFit e h).1,
      List.mem_append_right _ (coreFit e h).2⟩
  have off (e : Edge (m+1+p)) (h : e∈ignored) (hit : onPanel (Q++W) e) : False := by
    have q := available e (List.mem_filter.mp h).1 hit
    have now := Z.rest_blk_exact ▸ home_debit_support Z.restBlocks e q
    have no := (List.mem_filter.mp h).2
    simp [good] at no
    exact no now
  have perm : E₀.Perm (ignored++core) :=
    (List.filter_append_perm good E₀).symm.trans List.perm_append_comm
  have nd : core.Nodup := (prior.disjoint Z Z.internal_debits_nodup).filter _
  have h := Z.concrete_donor_stock tinyW
  dsimp at h
  refine ⟨core,ignored,perm,nd,coreFit,off,Nat.le_trans (nd.length_le_of_subset sub) h.2.2.1,?_⟩
  intro x
  have dn : (targetsInto core W x).Nodup := (debit_targets_nodup nd x).filter _
  apply Nat.le_trans (dn.length_le_of_subset ?_) (h.2.2.2 x)
  intro y hy
  have h1 := List.mem_filter.mp hy
  obtain ⟨e,em,eq⟩ := List.mem_map.mp h1.1
  have h2 := List.mem_filter.mp em
  exact List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨sub h2.1,h2.2⟩,eq⟩,h1.2⟩

end BHPT.SmallCore.Regular.Layout
