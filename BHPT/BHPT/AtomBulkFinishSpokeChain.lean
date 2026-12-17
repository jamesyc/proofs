module
public import BHPT.AtomBulkFinishMeasure

@[expose] public section

/-! # Exact spoke separation at a realized prefix

The target is not an extra independent color. Its near-name
test is the one already present in the ledger. We therefore
pay no second loss for an old predecessor when augmenting the
query by the final prescribed name.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(D i).newOrder.length}


theorem fixed_spoke_extend {Q : Name v g→Name v g→Prop} {r : Nat} {L : Trace v}
    {y : Fin v} (symm : ∀ {u z},Q u z→Q z u) (good : FixedQueryGood Q r i L)
    (guest : ¬Within Q (2*r) (.inr i) (.inl y))
    (far : ∀ x∈L,¬Within Q (2*r) (.inl x) (.inl y)) :
    FixedQueryGood Q r i (L++[y]) := by
  have ny : y∉L := fun h => far y h (radius_self _ _ _)
  have ready : ∀ u∈fixedQueryNames i L, ¬Within Q (2*r) u (.inl y) := by
    intro u m
    simp only [fixedQueryNames,List.mem_cons,List.mem_map] at m
    rcases m with rfl|⟨x,h,rfl⟩
    · exact guest
    · exact far x h
  have eq : fixedQueryNames i (L++[y])=fixedQueryNames i L++[.inl y] := by
    simp only [fixedQueryNames,List.map_append,List.map_cons,List.map_nil,List.cons_append]
  refine ⟨List.nodup_append.mpr ⟨good.1,by simp,?_⟩,?_⟩
  · intro a m b n h
    rw [List.mem_singleton] at n
    exact ny ((h.trans n) ▸ m)
  intro a m b n ne near
  rw [eq,List.mem_append,List.mem_singleton] at m n
  rcases m with m|rfl <;> rcases n with n|rfl
  · exact good.2 a m b n ne near
  · exact ready a m near
  · exact ready b n (radius_reverse symm near)
  · exact ne rfl

namespace BulkBoard
variable (B : BulkBoard R v c)
abbrev geometry := hubIncidence (rosterHome B.bank.roster)
noncomputable abbrev gate := B.sparse.ground B.bank.roster B.reach

theorem two (i) (A : NativeAnchorState D v O E) (good : D.Sound)
    (hk : (A.cur.A i).1<(D i).newOrder.length) :
    ((A.cur.A i).2.directLabels hk).length≤2 := by
  have h := (good i).earlierSmall ((D i).current (A.cur.A i).1 hk)
  simp only [AnchorTopology.earlier,List.length_append] at h
  change (((D i).direct ((D i).current (A.cur.A i).1 hk)).map (A.cur.A i).2.label).length≤2
  rw [List.length_map]
  omega

theorem present (early : B.Earlier) (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr)
    (names : B.label=Z.cur.label) {a} (m : a∈D.atGuest i)
    (hz : (D i).current (A.cur.A i).1 hk∈R.roster i .primary [] a) (u : Fin v) :
    u∈B.prior a ↔ u∈(A.cur.A i).2.directLabels hk := by
  have same : (((D i).direct ((D i).current (A.cur.A i).1 hk)).map (Z.cur.label i)) =
      (((D i).direct ((D i).current (A.cur.A i).1 hk)).map (A.cur.label i)) :=
    List.map_congr_left fun _ m => BulkPulse.retained M hit
      ((D i).all_earlier_placed (good i) _ hk (List.mem_append_left _ m))
  rw [B.primary_list early m hz,names,same]
  rfl

end BulkBoard

namespace BulkReport
variable (T : BulkReport B i)

theorem extended {r : Nat} (rad : 2*r≤B.reach) (pay : T.factor≠0)
    (early : B.Earlier) (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr)
    (names : B.label=Z.cur.label) {a} (m : a∈D.atGuest i)
    (hz : (D i).current (A.cur.A i).1 hk∈R.roster i .primary [] a)
    (old : FixedQueryGood B.geometry r i ((A.cur.A i).2.directLabels hk))
    (x : B.Idx a) (hw : T.width a x≠0) (live : T.payable a x) :
    FixedQueryGood B.geometry r i (((A.cur.A i).2.directLabels hk)++[(T.item a x).pivot]) := by
  have common : B.gate.common (B.job a).guest (pins (T.item a x).shape) := by
    classical
    apply Classical.byContradiction
    intro h
    have e := T.equal a m x hw
    rw [BulkDemand.multiplier,ite_eq_right h] at e
    exact pay e.symm
  refine fixed_spoke_extend (hub_incidence_symm _) old ?_ ?_
  · intro h
    refine common.1 _ (T.item a x).hit ?_
    rw [B.here m]
    exact B.gate.inside _ _ (radius_widen rad h)
  intro u l h
  exact live.2.2 u ((B.present early M hit names m hz u).mpr l) _
    (T.item a x).hit (radius_widen rad h)

end BulkReport
end BHPT.AtomPrep.PinMerge
