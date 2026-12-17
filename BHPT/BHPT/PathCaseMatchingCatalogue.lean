module
public import BHPT.PathCaseMatchingTail

@[expose] public section

/-! Actual Stage C paired-index receipt. Start from the physical palette
and masks, choose the unordered matching, then the common orientation. -/
namespace BHPT.PathCase.Relabel
open AtomPrep.PinSample Coins Nibble BHPT.SmallCore
open StageG.ConditionalBanks

/-- One common physical layout pays every frozen paired-pool projection
and every preregistered one-body bank test. Product center correction is
exact; total normalized paired error is strictly less than 3z when the
matching and orientation use the same z. The paper's endpoint-side tests
are not included here. -/
theorem choose_stageC_index_catalogue {b : Nat} {ι κ : Type}
    (o : Fin (hostOrder b)) (A : List (Fin (hostOrder b)))
    (len : A.length=2*b) (nd : A.Nodup) (out : o∉A) (cover : ∀ x,x≠o → x∈A)
    (T : List ι) (U : List κ) (H : Graph (hostOrder b))
    (Q : ι → Fin (hostOrder b)→Bool) (side : ι→Bool)
    (f₁ f₂ : κ → Fin (hostOrder b)→Bool) (Y₁ Y₂ : κ → List (Fin (hostOrder b)))
    (K : Nat) (z : Rat) (z0 : 0<z)
    (bigM : rawCutoff K z 4≤2*b) (bigS : rawCutoff K z 2≤b) (many : T.length+U.length≤b^K) :
    ∃ (L : SideLayout b) (ω : Fin b→Bool), L.special=o ∧ ω∈outcomes (List.finRange b) ∧
      (∀ i∈T,
        -z < (count L (Q i) (side i) ω:Rat)*(b:Rat)⁻¹-(unbanked L (Q i):Rat)/2*(b:Rat)⁻¹ ∧
        (count L (Q i) (side i) ω:Rat)*(b:Rat)⁻¹-(unbanked L (Q i):Rat)/2*(b:Rat)⁻¹ < z) ∧
      (∀ i∈U,
        let p := poolLabel H (f₁ i) (Y₁ i);
        let q := poolLabel H (f₂ i) (Y₂ i);
        let μ := (b:Rat)*((A.countP p:Rat)*(A.countP q:Rat) -
            (A.countP (fun x => p x && q x):Rat)) *
              ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹));
        let X := (pairCount L (pairedPools H (f₁ i) (f₂ i) (Y₁ i) (Y₂ i)) ω:Rat);
        -(3*z) < (X-μ)*(b:Rat)⁻¹ ∧ (X-μ)*(b:Rat)⁻¹ < 3*z) := by
  let p := fun i => poolLabel H (f₁ i) (Y₁ i)
  let q := fun i => poolLabel H (f₂ i) (Y₂ i)
  have many' : U.length≤(2*b)^K := Nat.le_trans (show U.length≤b^K by omega) (Nat.pow_le_pow_left (by omega) _)
  obtain ⟨W,perm,paid⟩ := choose_matching_products A b K nd len U many' p q z z0 bigM
  let wl := perm.length_eq.trans len
  let wn := perm.symm.nodup nd
  let L := layoutOfDraw o W wl wn (fun h => out (perm.subset h)) (fun x hx => perm.symm.subset (cover x hx))
  obtain ⟨ω,hw,one,two⟩ := choose_pool_catalogue L T U H Q side f₁ f₂ Y₁ Y₂ K z z0 bigS many
  refine ⟨L,ω,rfl,hw,one,?_⟩
  have bn : 0<b := by have h := (rawSizeReady K z 2 b bigS).1; have k := Nat.log2_le_self b; omega
  have bp : 0<(b:Rat) := Rat.natCast_pos.mpr bn
  have rk : (z*((2*b:Nat):Rat))*(b:Rat)⁻¹=2*z := by
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    calc
      z*(2*(b:Rat))*(b:Rat)⁻¹ = (2*z)*((b:Rat)*(b:Rat)⁻¹) := by grind only
      _ = 2*z := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt bp),Rat.mul_one]
  intro i hi
  have m := paid i hi
  have s := two i hi
  dsimp only at m s ⊢
  have center : pairCenter L (pairedPools H (f₁ i) (f₂ i) (Y₁ i) (Y₂ i)) =
      matchingCenter b (fun x y => p i x && q i y) W :=
    orientation_center_from_draw o W wl wn _ _ _
  rw [center] at s
  have lo := Rat.mul_lt_mul_of_pos_right m.1 (Rat.inv_pos.mpr bp)
  have up := Rat.mul_lt_mul_of_pos_right m.2 (Rat.inv_pos.mpr bp)
  rw [Rat.neg_mul,rk] at lo
  rw [rk] at up
  dsimp [p,q] at lo up
  have s₁ := s.1
  have s₂ := s.2
  simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul] at s₁ s₂ lo up ⊢
  exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.Relabel
