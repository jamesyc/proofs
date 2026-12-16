module
public import ErdosPosa.Localization
public import ErdosPosa.StarLift
public import ErdosPosa.MinorWidth
public import ErdosPosa.Bounds

@[expose] public section
namespace ErdosPosa

/-- This is the still-open uniform formalization obligation from §2, not a
library axiom. Bag size b corresponds to treewidth strictly less than b. -/
def SmallDenseWitness (V : Type) (b M : Nat) : Prop :=
  ∀ (G : Graph V) (xs : List V), xs.Nodup → 0 < xs.length →
    (6*b)*xs.length ≤ arcCount G xs →
    ∃ Y : List V, Y.Sublist xs ∧ Y.length ≤ M*logBudget xs.length ∧
      ¬Nonempty (TreeDecomposition G (fun v => v ∈ Y) b)

theorem logBudget_mono {a b : Nat} (h : a ≤ b) : logBudget a ≤ logBudget b := by
  have hp := (Nat.le_log2 (show a+1 ≠ 0 by omega)).mp
    (Nat.le_refl (Nat.log2 (a+1)))
  have hn := (Nat.le_log2 (show b+1 ≠ 0 by omega)).mpr
    (Nat.le_trans hp (Nat.add_le_add_right h 1))
  exact Nat.add_le_add_right hn 1

/-- The density localization and sparse-minor argument of §4.1, up to
extracting a small model from the resulting smaller, still-dense graph.
Inputs are exactly the §2 small-width obstruction and the excluded-grid
corollary for H. -/
theorem small_model_from_very_dense {V P : Type} {H : Graph P} {G : Graph V}
    {xs : List V} {b w M : Nat}
    (denseWitness : SmallDenseWitness V b M)
    (excludedWidth : ∀ (S : Region V) (L : List V), (∀ v, S v → v ∈ L) → (¬HasModel H G S) →
      Nonempty (TreeDecomposition G S b))
    (tw : TreeDecomposition G (fun v => v ∈ xs) w)
    (hnd : xs.Nodup) (hw : 0 < w) (hn : 0 < xs.length)
    (hdense : (2*(6*b))*xs.length ≤ arcCount G xs) :
    ∃ Y : List V, Y.Sublist xs ∧ Y.length ≤ M*logBudget (12*w) ∧
      HasModel H G (fun v => v ∈ Y) := by
  obtain ⟨Z,hZ,hZn,hZsize,hD⟩ := density_localization_threshold tw hnd hw hn hdense
  obtain ⟨Y,hY,hYsize,hWidth⟩ := denseWitness G Z (hZ.nodup hnd) hZn hD
  classical
  exact ⟨Y,hY.trans hZ,
    Nat.le_trans hYsize (Nat.mul_le_mul_left M (logBudget_mono hZsize)),
    Classical.byContradiction (fun h => hWidth (excludedWidth _ Y (fun _ hh => hh) h))⟩

end ErdosPosa
