module
public import BHPT.SmallCoreRoundingExtract

@[expose] public section

/-! Round explicit rational edge-copy capacities simultaneously at
both shores. The common denominator is a positive natural number. -/
namespace BHPT.SmallCore.BipartiteCopies

def floorWeight (sum D : Nat) : Nat := sum/D
def ceilWeight (sum D : Nat) : Nat := sum/D + if sum%D=0 then 0 else 1

theorem weight_width (sum D : Nat) :
    floorWeight sum D≤ceilWeight sum D ∧ ceilWeight sum D≤floorWeight sum D+1 := by
  unfold floorWeight ceilWeight
  split <;> omega

theorem weight_interval (sum D : Nat) (positive : 0<D) :
    D*floorWeight sum D≤sum ∧ sum≤D*ceilWeight sum D := by
  have f := Nat.mod_add_div sum D
  have rem := Nat.mod_lt sum positive
  unfold floorWeight ceilWeight
  by_cases h : sum%D=0
  · simp only [ite_eq_left h,Nat.add_zero]
    omega
  · simp only [ite_eq_right h,Nat.mul_succ]
    omega

variable {l r p : Nat} (G : BipartiteCopies l r p)

def explicitBox (w : Fin p→Nat) (D : Nat) (positive : 0<D) (limited : ∀ e,w e≤D) :
    G.RoundBox w D where
  positive := positive
  limited := limited
  lowLeft := fun a => floorWeight (G.weightedLeft w a) D
  highLeft := fun a => ceilWeight (G.weightedLeft w a) D
  lowRight := fun b => floorWeight (G.weightedRight w b) D
  highRight := fun b => ceilWeight (G.weightedRight w b) D
  leftWidth := fun a => weight_width (G.weightedLeft w a) D
  rightWidth := fun b => weight_width (G.weightedRight w b) D
  leftBox := fun a => weight_interval (G.weightedLeft w a) D positive
  rightBox := fun b => weight_interval (G.weightedRight w b) D positive

/-- One original edge subset realizes the rounded degree on the
left role and the rounded degree on the right role simultaneously. -/
theorem round_weights (w : Fin p→Nat) (D : Nat) (positive : 0<D) (limited : ∀ e,w e≤D) :
    ∃ K : List (Fin p), K.Nodup ∧
      (∀ a, floorWeight (G.weightedLeft w a) D≤(bucket K G.left a).length ∧
        (bucket K G.left a).length≤ceilWeight (G.weightedLeft w a) D) ∧
      (∀ b, floorWeight (G.weightedRight w b) D≤(bucket K G.right b).length ∧
        (bucket K G.right b).length≤ceilWeight (G.weightedRight w b) D) := by
  obtain ⟨S⟩ := (G.explicitBox w D positive limited).round
  exact ⟨S.kept,S.distinct,S.leftInterval,S.rightInterval⟩

end BHPT.SmallCore.BipartiteCopies
