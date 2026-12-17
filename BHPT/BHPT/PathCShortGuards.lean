module
public import BHPT.PathCFromRealB

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge ConditionalBanks
variable {b m g : Nat} {Fam : Family m} {B : (i : Fin m)→BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
local notation "V" => Fin (hostOrder b)

/-- Stage C's stock and sequential routing room come from the very
same unlabelled J2 observations as the subsequent E launch.
This is a deterministic use of the original roster, not a new draw. -/
theorem LaunchReads.short_guards {o : V} {raw : Fin m→V→Bool}
    {fOwner : Fin g→Fin m} {tag : Fin m→Bool} {k scat : Nat} {ξ d u uF c Y Z : Rat}
    (R : LaunchReads I o raw fOwner tag k ξ d u uF c Y Z scat)
    (d0 : 0≤d) (d1 : d≤1) (u0 : 0≤u)
    (stock : ((5*oddRadius (hostOrder b)+1:Nat):Rat)+ξ≤Y)
    (room : ((64*oddRadius (hostOrder b):Nat):Rat)+ξ<u*d^2*((2*b:Nat):Rat)) :
    let J2 := (List.finRange m).filter tag
    J2.Nodup ∧
    (∀ x y,x≠y→x≠o→y≠o→5*oddRadius (hostOrder b)+1≤
      (J2.filter (fun a=>raw a x && raw a y)).length) ∧
    (∀ a∈J2,∀ X : List V,X.Nodup→X.length≤2→(∀ x∈X,x≠o)→
      64*oddRadius (hostOrder b)<(PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X).length) := by
  intro J2
  have nd := (List.nodup_finRange m).filter tag
  refine ⟨nd,?_,?_⟩
  · intro x y ne xo yo
    have h := (R.j2Free x y ne xo yo).down
    have s : (J2.filter (fun a=>raw a x && raw a y)).length =
      (List.finRange m).countP (fun a=>(raw a x && raw a y) && tag a) := by
      unfold J2
      rw [List.countP_eq_length_filter,List.filter_filter]
    rw [s]
    apply Rat.natCast_le_natCast.mp
    grind only
  · intro a ha X nx sz away
    have ta := (List.mem_filter.mp ha).2
    have h := ((R.shortRow a ta).count X nx (by omega) away).down
    rw [oddPalette_len] at h
    have p : d^2≤d^X.length := by
      have cases : X.length=0∨X.length=1∨X.length=2 := by omega
      rcases cases with h|h|h
      · rw [h,Rat.pow_zero];exact (unit_pow ⟨d0,d1⟩ 2).2
      · rw [h,Rat.pow_one,show d^2=d*d by simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]]
        simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right d1 d0
      · rw [h];exact Rat.le_refl
    have q := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left p u0)
      (Rat.natCast_nonneg (a:=2*b))
    let D := (oddPalette o).filter (poolLabel I.residual (raw a) X)
    have dn : D.Nodup := (oddPalette_nd o).filter _
    have s : D⊆PathMenu.eligible (k:=0) I.residual (fun _=>raw a) 0 X := by
      intro x hx
      have z := (List.mem_filter.mp hx).2
      unfold poolLabel at z
      rw [PathMenu.mem_eligible]
      simp only [Bool.and_eq_true,List.all_eq_true,adjBit_true] at z
      exact z
    have ip := dn.length_le_of_subset s
    rw [List.countP_eq_length_filter] at h
    change _≤(D.length:Rat)+ξ at h
    have up := Rat.natCast_le_natCast.mpr ip
    apply Rat.natCast_lt_natCast.mp
    grind only

end BHPT.PathCase.StageG.CPanel
