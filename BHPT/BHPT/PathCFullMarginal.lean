module
public import BHPT.PathCJ1OddDraw

@[expose] public section

/-! Whole pre-label A/B tests use N vertices; the Stage C draw uses
N-1. Deleting the one special site changes the observed count and
its scalar center by values in [0,1], hence costs one, not two. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine Relabel ConditionalBanks
variable {b : Nat}
local notation "V" => Fin (hostOrder b)

theorem active_marginal (o : V) (H : Graph (hostOrder b))
    {d u ξ : Rat} {f : V→Bool}
    (uUnit : 0≤u ∧ u≤1) (dUnit : 0≤d ∧ d≤1)
    (raw : ∀ X : List V, X.Nodup → X.length≤8 → (∀ x∈X,x≠o) →
      Near (((List.finRange (hostOrder b)).countP (poolLabel H f X)):Rat)
        (u*d^X.length*(hostOrder b:Rat)) ξ) :
    Marginal (oddPalette o) o H d (ξ+1) f u := by
  refine ⟨uUnit,?_⟩
  intro X nx sx away
  have q := raw X nx sx away
  let w := u*d^X.length
  have wUnit : 0≤w ∧ w≤1 := unit_mul uUnit (unit_pow dUnit X.length)
  have p := (List.perm_cons_erase (List.mem_finRange o)).countP_eq (p:=poolLabel H f X)
  rw [List.countP_cons] at p
  have eq := congrArg (fun n : Nat=>(n:Rat)) p
  simp only [Rat.natCast_add] at eq
  let e := ((if poolLabel H f X o then 1 else 0 : Nat):Rat)
  have e0 : 0≤e := Rat.natCast_nonneg
  have e1 : e≤1 := by
    unfold e
    by_cases h : poolLabel H f X o=true
    · simp [h]
    · have z := Bool.eq_false_iff.mpr h
      simpa [z] using (by decide : (0:Rat)≤1)
  have len : (hostOrder b:Rat)=((oddPalette o).length:Rat)+1 := by
    rw [oddPalette_len,hostOrder,Rat.natCast_add,Rat.natCast_ofNat]
  change Near _ (w*(hostOrder b:Rat)) ξ at q
  rw [len,Rat.mul_add,Rat.mul_one] at q
  change (↑((List.finRange (hostOrder b)).countP (poolLabel H f X)):Rat)=
    (↑((oddPalette o).countP (poolLabel H f X)):Rat)+e at eq
  obtain ⟨a,c⟩ := q
  change Near _ (w*((oddPalette o).length:Rat)) (ξ+1)
  constructor <;> grind only

end BHPT.PathCase.StageG.CPanel
