module
public import BHPT.PathChestRelativeFork

@[expose] public section

/-! A sharp fork reading for the common-neighbour lower bound, and
a simultaneous coarse certificate for all subsequent congestion
bounds. Both certificates use one and the same matching. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b k t R : Nat} {v : Data b} {U : Pages b} {W : Volume b} {IO OI : Sheets b}
  {η : Rat} {Z : List (Fin b)}

structure RelativeSweep (v : Data b) (Z : List (Fin b)) (ε g : Rat) (D : List (Trio b)) : Prop
    extends Partial v D where
  outer : ∀ c, ∀ u ∈ sites v.O, c ≠ u.1 →
    neighbours (residual v.E D) c v.O [u] ≤ ε
  one : ∀ c, ∀ u ∈ sites (domain v), c ≠ u.1 → ∀ L ∈ samples v Z,
    (∀ x ∈ L, Straddles v u x) →
      Small (ε+mass L*g)
        (neighbours (residual v.E D) c L [u] - v.ρ*neighbours v.E c L [u])
  two : ∀ c, ∀ u ∈ sites v.O, ∀ w ∈ sites v.O, c ≠ u.1 → c ≠ w.1 → u ≠ w →
    Small (ε+mass v.I*(3*v.ρ*g))
      (neighbours (residual v.E D) c v.I [u,w] - v.ρ*v.ρ*neighbours v.E c v.I [u,w])

theorem RelativeSweep.drop {D : List (Trio b)} {ε g : Rat}
    (h : RelativeSweep v Z ε g D) (tame : 2*v.ρ ≤ 1) (g0 : 0 ≤ g) :
    Sweep v Z ε g D := by
  refine ⟨h.toPartial,h.outer,h.one,?_⟩
  intro c u hu w hw hn gn ne
  exact (h.two c u hu w hw hn gn ne).absorb (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (by grind : 3*v.ρ ≤ 2) g0) (mass0 _)))

theorem relative_sweep (s : Split v) (a : Damped v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1)
    (z : Z.Nodup) (sub : Z ⊆ v.I)
    (big : precision k R ≤ t) (pos : 0 < η)
    (size : sweepCut k η ≤ (domain v).length)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (domain v) q)
    (extra : menus.length ≤ (domain v).length^9) :
    ∃ D, RelativeSweep v Z (η*mass (domain v)) ((v.ρ*levelGap k t)) D ∧
      ∀ q ∈ menus, Small (η*mass (domain v))
        (recorded D q - predicted (sheet s a.density) q) := by
  have h : 10 ≤ (domain v).length :=
    Nat.le_trans (by decide : 10 ≤ 65536) (Nat.le_trans (Nat.le_max_left ..) size)
  let L := all_stars v Z ++ all_forks v ++ menus
  have valid : ∀ q ∈ L, Clean (domain v) q := by
    intro q hq
    rcases List.mem_append.mp hq with left | right
    · rcases List.mem_append.mp left with r | p
      · exact stars_ok s z sub r
      exact forks_ok s p
    exact safe _ right
  obtain ⟨D,P,m⟩ := relative_native_round s a val simple bal big pos size L valid (list_cost Z h extra)
  have A : ∀ q ∈ all_stars v Z, Small (η*mass (domain v))
      (recorded D q - predicted (sheet s a.density) q) :=
    fun q hq => m q (List.mem_append_left _ (List.mem_append_left _ hq))
  have B : ∀ q ∈ all_forks v, Small (η*mass (domain v))
      (recorded D q - predicted (sheet s a.density) q) :=
    fun q hq => m q (List.mem_append_left _ (List.mem_append_right _ hq))
  have inside : sites v.O ⊆ sites (domain v) := sub_sites (List.subset_append_right ..)
  refine ⟨D,⟨P,?_,?_,?_⟩,fun q hq => m q (List.mem_append_right _ hq)⟩
  · intro c u hu ne
    have p := (A _ (in_stars ne (inside hu) (right_sample v Z))).hi
    rw [read_star val P.valid ne,relative_survey_outer s a (at_site.mp hu) (List.Subset.refl _)] at p
    grind
  · intro c u hu ne F hF cross
    exact relative_restore_star s a val P ne cross (A _ (in_stars ne hu hF))
  · intro c u hu w hw hn gn ne
    exact relative_restore_fork s a val P rate hn gn
      (fun _ hx => .inl ⟨hx,at_site.mp hu⟩)
      (fun _ hx => .inl ⟨hx,at_site.mp hw⟩)
      (B _ (in_forks hn gn ne (inside hu) (inside hw)))

end BHPT.PathCase.Engine.Round
