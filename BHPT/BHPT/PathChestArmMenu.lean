module
public import BHPT.PathChestArmBudget

@[expose] public section

/-! Payment from real four-edge gates: all K, occupancy and split
amplifier bounds correspond to the original table. The sampling
parameters may be extravagant; no asymptotic choice is assumed. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)
open WeightedSplit BHPT.AtomPrep.PinMerge

structure Room (v m t r : Nat) (D τ Δ : Rat) where
  ζ : Rat
  Samp : Nat
  K0 : Nat
  τ0 : 0<τ
  τ1 : τ≤1
  D1 : 1≤D
  pos : 0<ζ
  small : ζ≤τ/8
  gap : 385*ζ≤Δ
  start : 0<Samp
  rent : (r+1)*Samp≤v
  split : rawCutoff K0 ζ (exposure (splitAmplifier ζ*(528*D)) (splitAmplifier ζ*1) 7)≤Samp
  rows : 2*t+AtomResourceCount t v m+m+v+v≤Samp^K0
  cap : r*v.log2^3≤v
  big : bulkVacancyCutoff 3 8 18 (D*splitAmplifier ζ) (1-ζ) (D*splitAmplifier ζ) (1-ζ) ζ≤v


theorem buy {r : Nat} {w d l h ρ κ e P τ Δ : Rat}
    (bands : Bands D w d l h) (gates : Gates D w d l h ρ κ e)
    (S : Room (hostOrder b) m (DBook.keys j q).length (2*r) P τ Δ)
    (e1 : τ+e≤ρ) (s1 : τ+e≤κ)
    (floor : (((hostOrder b)^3:Nat):Rat) ≤ P*(l^3*(w^3*d^4)))
    (guests : m≤2*hostOrder b) (r0 : 1≤r) (spread : ∀ x y,DHall.hits D.links x y≤r) :
    ∃ M : MenuPlan D.roster.templates 8 18 Δ,
      DVisible D (remain M.T M.w) ρ κ e ∧ M.τ=τ := by
  have d1 := S.D1
  have p := S.pos
  have h0 := Rat.le_of_lt p
  obtain ⟨R,slack⟩ := pressures D bands gates (by grind only) (Rat.le_of_lt S.τ0)
    S.τ1 e1 s1 floor guests r0 spread
  have a0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=13) p))
  have samp : S.Samp≤hostOrder b := Nat.le_trans (by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right S.Samp (show 1≤2*r+1 by omega)) S.rent
  have x0 : 1≤528*P := by grind only
  have pos (a : Bool) : 0<matchingBit (1-S.ζ) a := by
    have := split_probability S.small S.τ1 a
    grind only
  have price := NativeSplit.pair_at_sample _ _ R S.Samp S.start S.rent
  have num : 8*((3:Rat)+3*3+2*3*3*3)*(P/1)=528*P := by grind only
  simp only [Rat.natCast_ofNat,num] at price
  have gap : transferError 8 S.ζ S.ζ S.ζ≤Δ := by
    have := S.gap
    unfold transferError
    rw [Rat.natCast_ofNat]
    grind only
  have unit := D.roster.uniform_mass (free D) (fun a =>
    Chain.table_nonempty (jobs D a) (bands a))
  refine ⟨⟨_,_,3,2*r,P,1,R,unit,τ,S.ζ,S.ζ,splitAmplifier S.ζ,528*P,S.ζ,
    S.τ0,S.τ1,h0,p,S.small,S.small,a0,x0,p,pos,
    fun x k z => split_amplifier p S.small S.τ1 x k (by omega),
    slack,S.Samp,samp,guests,price,fun a _ => degree D a,S.K0,by decide,S.split,
    ?_,S.cap,S.big,gap⟩,visible D bands gates,rfl⟩
  rw [split_rows]
  exact S.rows

end BHPT.PathCase.StageG.Arm
