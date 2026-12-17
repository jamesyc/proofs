module
public import BHPT.SolSignedForkColumn
public import BHPT.TerminalMarkScaffold
public import BHPT.AtomDecompBBbill

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    (P : BulkPaint v g c) (normal term : Fin c) (y z : Fin v)
    (f : D.LeafID→Rat)

local notation "src" => fun i=> (guestSlotPort i y,normal)
local notation "dst" => fun i=> (guestSlotPort i z,term)

/-- Ordinary part of I(direction): combine all coefficients for a
guest before the public paint probe, not after finding parent images.
The terminal slot paint is read on the shared tape. -/
noncomputable def ordinaryDirectionFork : SignedFork v g c g where
  key := Sum.inr
  inj _ _ h := Sum.inr.inj h
  ports i := [src i,dst i]
  width _ := Nat.le_refl _
  seen i := by
    intro w hw
    change w ∈ [.color (guestSlotPort i y) normal,.color (guestSlotPort i z) term] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact .inl (congrArg Prod.fst (BulkGauge.slot i y normal)).symm
    · exact .inl (congrArg Prod.fst (BulkGauge.slot i z term)).symm
  weight i := (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner f y i*P.density (dst i)

theorem ordinary_direction_clean (home : Fin g→Fin v→Prop) (r : Nat)
    (away : ¬Within (hubIncidence home) (r+r) (.inl y) (.inl z)) :
    ∀ i,BulkGauge.clean ((J.ordinaryDirectionFork P normal term y z f).ports i) home r := by
  intro i
  change ([.color (guestSlotPort i y) normal,.color (guestSlotPort i z) term] :
    List (BulkWire v g c)).Pairwise (BulkWire.Separated home r)
  refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
  intro w hw
  rw [List.mem_singleton.mp hw]
  exact BulkGauge.fork (.inr (BulkGauge.slot i y normal)) (.inr (BulkGauge.slot i z term)) away

theorem ordinary_direction_valid (lowN : ∀ i,0<P.density (src i)) (lowT : ∀ i,0<P.density (dst i)) :
    ∀ i,BulkGauge.valid P ((J.ordinaryDirectionFork P normal term y z f).ports i) := by
  intro i p m
  change p∈[src i,dst i] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact lowN _
  · exact lowT _

theorem ordinary_direction_coeff (a : Rat) (a0 : 0<a)
    (lowN : ∀ i,a≤P.density (src i)) (lowT : ∀ i,0<P.density (dst i))
    (cap : ∀ u,Box (f u) 1) (i : Fin g) :
    let Q := J.ordinaryDirectionFork P normal term y z f
    Box (Q.weight i*BulkGauge.gain P (Q.ports i)) ((2*a⁻¹)*(v:Rat)⁻¹) := by
  intro Q
  rw [show Q.weight i*BulkGauge.gain P (Q.ports i)=
      ((v:Rat)⁻¹*J.parentCensus J.ordinaryOwner f y i)*(P.density (src i))⁻¹ by
    have hinv := Rat.mul_inv_cancel (P.density (dst i)) (Rat.ne_of_gt (lowT i))
    change (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner f y i*P.density (dst i)*
      ((P.density (src i))⁻¹*((P.density (dst i))⁻¹*1))=_
    rw [Rat.mul_one]
    grind]
  have num := J.parent_census_cap J.ordinaryOwner f cap y i
  have h0 : 0<P.density (src i) := by have z := lowN i; grind
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr h0)
  have le : (P.density (src i))⁻¹≤a⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ h0
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt h0)]
    have h := Rat.mul_le_mul_of_nonneg_left (lowN i) (Rat.le_of_lt (Rat.inv_pos.mpr a0))
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt a0)] at h
  have h1 : Box (P.density (src i))⁻¹ a⁻¹ := ⟨by grind,le⟩
  have y0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have h2 : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  exact ((h2.mul num).mul h1).weaken (by grind)

end BHPT.AtomPrep.AtomDecomposition.TipBook
