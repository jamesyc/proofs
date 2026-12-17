module
public import BHPT.PathChestSlotScale

@[expose] public section

/-! The actual uniform Stage E path menu from measured pointwise gates;
neither the physical nor the slot slack is an assumed bound on
candidate incidence. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary NativeSplit WeightedSplit
  BHPT.AtomPrep.PinMerge Engine

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {w d l h : Rat} {W : Option Bool→CountWindow}

theorem assemble_menu {r : Nat} {D τ jobs hits Δ : Rat}
    (H : PressureInput E w d l h W) (S : SampleRoom (hostOrder b) m t r D τ Δ)
    (floor : (((hostOrder b)^6:Nat):Rat) ≤ D*(l^6*(w^6*d^7)))
    (guests : m≤2*hostOrder b) (r0 : 1≤r) (scat : scatteredEnds E r)
    (info : SlotInventory E jobs hits) (slots : slotCost w d l h jobs hits≤1-τ)
    (caps : ∀ k,(W k).upper w d l h≤1-τ) :
    ∃ M : MenuPlan E.roster.templates 8 17 Δ, OriginalMenu E M ∧ M.τ=τ := by
  have d1 := S.D1
  have p := S.pos
  have h0 := Rat.le_of_lt p
  obtain ⟨R,slack⟩ := six_pressures E H (by grind only) (Rat.le_of_lt S.τ0) S.τ1
    floor guests r0 scat info slots caps
  have a0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=13) p))
  have samp : S.Samp≤hostOrder b := Nat.le_trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right S.Samp (show 1≤r+1 by omega)) S.rent
  have x0 : 1≤splitPairCost D := by unfold splitPairCost; grind only
  have pos (a : Bool) : 0<matchingBit (1-S.ζ) a := by
    have := split_probability S.small S.τ1 a
    grind only
  have price := NativeSplit.pair_at_sample _ _ R S.Samp S.start S.rent
  have num : 8*((6:Rat)+6*6+2*6*6*6)*(D/1)=splitPairCost D := by
    unfold splitPairCost
    grind only
  simp only [Rat.natCast_ofNat,num] at price
  have gap : transferError 8 S.ζ S.ζ S.ζ≤Δ := by
    have := S.gap
    unfold transferError
    rw [Rat.natCast_ofNat]
    grind only
  refine ⟨⟨_,_,6,r,D,1,R,six_unit E H,τ,S.ζ,S.ζ,splitAmplifier S.ζ,splitPairCost D,S.ζ,
    S.τ0,S.τ1,h0,p,S.small,S.small,a0,x0,p,pos,split_amplifier p S.small S.τ1,slack,
    S.Samp,samp,guests,price,fun a _ => physical_degree E a,S.K0,by decide,S.split,
    ?_,S.cap,S.big,gap⟩,⟨rfl,HEq.rfl⟩,rfl⟩
  rw [split_rows]
  exact S.rows

end BHPT.PathCase.StageG
