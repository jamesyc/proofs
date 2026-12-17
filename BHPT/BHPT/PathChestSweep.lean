module
public import BHPT.PathChestSelectorCost

@[expose] public section

/-! A simultaneous integral partial decomposition with all
cover-down vacancy observations and any first-layer guest menu.
Errors are in counts, and the graph on the inner labels is left
intact. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b k t R : Nat} {v : Data b} {U : Pages b} {W : Volume b} {IO OI : Sheets b}
  {η : Rat} {Z : List (Fin b)}

structure Sweep (v : Data b) (Z : List (Fin b)) (ε g : Rat) (D : List (Trio b)) : Prop
    extends Partial v D where
  outer : ∀ c, ∀ u ∈ sites v.O, c ≠ u.1 →
    neighbours (residual v.E D) c v.O [u] ≤ ε
  one : ∀ c, ∀ u ∈ sites (domain v), c ≠ u.1 → ∀ L ∈ samples v Z,
    (∀ x ∈ L, Straddles v u x) →
      Small (ε+mass L*g)
        (neighbours (residual v.E D) c L [u] - v.ρ*neighbours v.E c L [u])
  two : ∀ c, ∀ u ∈ sites v.O, ∀ w ∈ sites v.O, c ≠ u.1 → c ≠ w.1 → u ≠ w →
    Small (ε+mass v.I*(2*g))
      (neighbours (residual v.E D) c v.I [u,w] - v.ρ*v.ρ*neighbours v.E c v.I [u,w])

def sweepCut (k : Nat) (η : Rat) := nativeCut k 10 η

theorem sweep (s : Split v) (a : Panel v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1)
    (z : Z.Nodup) (sub : Z ⊆ v.I)
    (big : precision k R ≤ t) (pos : 0 < η)
    (size : sweepCut k η ≤ (domain v).length)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (domain v) q)
    (extra : menus.length ≤ (domain v).length^9) :
    ∃ D, Sweep v Z (η*mass (domain v)) (levelGap k t) D ∧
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
  obtain ⟨D,P,m⟩ := native_round s a val simple bal big pos size L valid (list_cost Z h extra)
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
    rw [read_star val P.valid ne,survey_outer s a (at_site.mp hu) (List.Subset.refl _)] at p
    grind
  · intro c u hu ne F hF cross
    exact restore_star s a val P ne cross (A _ (in_stars ne hu hF))
  · intro c u hu w hw hn gn ne
    exact restore_fork s a val P rate hn gn
      (fun _ hx => .inl ⟨hx,at_site.mp hu⟩)
      (fun _ hx => .inl ⟨hx,at_site.mp hw⟩)
      (B _ (in_forks hn gn ne (inside hu) (inside hw)))

end BHPT.PathCase.Engine.Round
