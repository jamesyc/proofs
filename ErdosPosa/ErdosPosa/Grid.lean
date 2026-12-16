module
public import ErdosPosa.Bounds

@[expose] public section
namespace ErdosPosa

private theorem grid_horizontal (s : Nat) (j : Fin (s+1)) :
    ∀ i : Nat, ∀ hi : i < s+1, Reach (grid (s+1)) allVertices (0,j) (⟨i,hi⟩,j) := by
  intro i
  induction i with
  | zero => intro hi; exact .refl trivial
  | succ i ih =>
    intro hi
    exact (ih (by omega)).step (Or.inr ⟨rfl,Or.inl rfl⟩) trivial

private theorem grid_vertical (s : Nat) (i : Fin (s+1)) :
    ∀ j : Nat, ∀ hj : j < s+1, Reach (grid (s+1)) allVertices (i,0) (i,⟨j,hj⟩) := by
  intro j
  induction j with
  | zero => intro hj; exact .refl trivial
  | succ j ih =>
    intro hj
    exact (ih (by omega)).step (Or.inl ⟨rfl,Or.inl rfl⟩) trivial

theorem grid_connected (s : Nat) : Connected (grid (s+1)) := by
  have fromOrigin (xy : Fin (s+1) × Fin (s+1)) :
      Reach (grid (s+1)) allVertices (0,0) xy :=
    (grid_vertical s 0 xy.2.val xy.2.isLt).trans (grid_horizontal s xy.2 xy.1.val xy.1.isLt)
  intro a b
  exact (fromOrigin a).reverse.trans (fromOrigin b)

abbrev gridOrder (h : Nat) : Nat := gridSide h * gridSide h

/-- Sections 1 and 5 together. The graph used here really is the square grid,
and packings transfer by composing branch-set models. The explicit hypotheses
name the external graph-minor and piercing results and the retirement step. -/
theorem planar_polynomial_bound_relative
    {V P : Type} {H : Graph P} {G : Graph V} {R : Region V}
    {h k B p C a w u : Nat}
    (hk : ¬Nonempty (Packing H G R (k+1)))
    (grid_universality : Model H (grid (gridSide h)))
    (hw : w ≤ (B*(gridOrder h+1)*(k+1))^p)
    (hu : u ≤ (B*(gridOrder h+1))^p)
    (copy_exclusion : (¬HasModel (copyGraph (grid (gridSide h)) (k+1)) G R) →
      Nonempty (TreeDecomposition G R w))
    (retirement : ∀ S, TreeDecomposition G S w →
      HasModel (grid (gridSide h)) G S →
      Nonempty (Retirement (grid (gridSide h)) G S
        (C*(gridOrder h+1)^a*logBudget w)))
    (grid_exclusion : ∀ S, (∀ ⦃v⦄, S v → R v) → (¬HasModel (grid (gridSide h)) G S) →
      Nonempty (TreeDecomposition G S u))
    (alon : ∀ S, TreeDecomposition G S u →
      (¬Nonempty (Packing H G S (k+1))) →
      ∃ Y : List V, Y.length ≤ 2*u*h^2*k ∧ Cover H G S Y) :
    ∃ Z : List V,
      Z.length ≤ (C*(gridOrder h+1)^a*(p*(B+gridOrder h+3)+2)
                  +2*(B*(gridOrder h+1))^p*h^2)*k*logBudget k ∧ Cover H G R Z := by
  let a₁ := C*(gridOrder h+1)^a*(p*(B+gridOrder h+3)+2)
  let a₂ := 2*(B*(gridOrder h+1))^p*h^2
  obtain ⟨Z,hZ,hc⟩ := transfer_cover hk grid_universality
    (c := a₁*k*logBudget k) (d := 2*u*h^2*k)
    (fun hpack =>
      connected_polynomial_bound (grid_connected (2*h)) hpack hw copy_exclusion retirement)
    grid_exclusion alon
  have ha₂ : 2*u*h^2*k ≤ a₂*k*logBudget k := by
    have hu' := Nat.mul_le_mul_right k
      (Nat.mul_le_mul_right (h^2) (Nat.mul_le_mul_left 2 hu))
    exact Nat.le_trans hu' (Nat.le_mul_of_pos_right _ (by simp [logBudget]))
  refine ⟨Z,Nat.le_trans hZ ?_,hc⟩
  change a₁*k*logBudget k+2*u*h^2*k ≤ (a₁+a₂)*k*logBudget k
  rw [Nat.add_mul, Nat.add_mul]
  omega

end ErdosPosa
