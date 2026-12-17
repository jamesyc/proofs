module
public import BHPT.SmallCoreHall
public import BHPT.InfluenceCauchy

@[expose] public section

/-! The two finite Hall implications used in paying the actual parity
leaves. The first supplies one different leaf for every target, before
restricting to the targets with odd discrepancy. The second pairs a
balanced split of remaining leaves with distinct guests and parents.
The estimates producing the orientation and the moment budgets are
separate from these deterministic statements. -/

namespace BHPT.PathCase

open BHPT.SmallCore

namespace ParityHall

variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {r : α → β → Prop} [DecidableRel r]

/-- If each target has at least q leaves and every leaf set of size
at least the global surplus reaches more than |Y|-q targets, then the
desired target-to-leaf assignment exists. -/
theorem selectTargets {Y : List α} {X : List β} (yd : Y.Nodup) (xd : X.Nodup)
    (q : Nat) (room : Y.length ≤ X.length)
    (small : ∀ a ∈ Y, q ≤ (Hall.neighbors r [a] X).length)
    (spread : ∀ W : List β, W.Nodup → W ⊆ X → X.length-Y.length ≤ W.length →
      Y.length < q + (Hall.neighbors (fun y x => r x y) W Y).length) :
    Nonempty (Hall.Selection r Y X) := by
  apply Hall.solve r yd xd
  intro S sd sy
  by_cases z : S = []
  · simp [z]
  by_cases hq : S.length ≤ q
  · obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp
      (by rw [List.length_pos_iff]; exact z)
    have sub : Hall.neighbors r [a] X ⊆ Hall.neighbors r S X := by
      intro x hx
      obtain ⟨xb, b, ba, hb⟩ := (Hall.mem_neighbors r).mp hx
      have e := List.mem_singleton.mp ba
      exact (Hall.mem_neighbors r).mpr ⟨xb, b, e.symm ▸ ha, hb⟩
    exact Nat.le_trans hq (Nat.le_trans (small a (sy ha))
      ((Hall.neighbors_nodup r [a] xd).length_le_of_subset sub))
  apply Classical.byContradiction
  intro bad'
  have bad : (Hall.neighbors r S X).length < S.length := by omega
  let N := Hall.neighbors r S X
  let W := Hall.without X N
  have nd : N.Nodup := Hall.neighbors_nodup r S xd
  have nx : N ⊆ X := fun _ h => ((Hall.mem_neighbors r).mp h).1
  have wPart := Hall.length_without xd nd nx
  have sLen := sd.length_le_of_subset sy
  have wLen : X.length - Y.length ≤ W.length := by
    change N.length < S.length at bad
    change N.length + W.length = X.length at wPart
    omega
  have wSub : W ⊆ X := fun _ h => (Hall.mem_without.mp h).1
  let V := Hall.neighbors (fun y x => r x y) W Y
  have wide := spread W (Hall.without_nodup xd) wSub wLen
  have joined : (S ++ V).Nodup := by
    refine List.nodup_append.mpr ⟨sd, Hall.neighbors_nodup _ _ yd, ?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨_, x, xw, h⟩ := (Hall.mem_neighbors (fun y x => r x y)).mp hb
    have hx := Hall.mem_without.mp xw
    exact hx.2 ((Hall.mem_neighbors r).mpr ⟨hx.1,a,ha,h⟩)
  have sub : S ++ V ⊆ Y := by
    intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact sy h
    · exact ((Hall.mem_neighbors (fun y x => r x y)).mp h).1
  have sz := joined.length_le_of_subset sub
  change Y.length < q + V.length at wide
  rw [List.length_append] at sz
  omega

/-- An elementary dense balanced Hall lemma, avoiding a path/cycle
theorem in the residual parity pairing. -/
theorem selectBalanced {A : List α} {B : List β} (ad : A.Nodup) (bd : B.Nodup)
    (q : Nat) (equal : A.length = B.length) (half : A.length ≤ 2*q)
    (outlet : ∀ a ∈ A, q ≤ (Hall.neighbors r [a] B).length)
    (inlet : ∀ b ∈ B, q ≤ (Hall.neighbors (fun y x => r x y) [b] A).length) :
    Nonempty (Hall.Selection r A B) := by
  apply Hall.solve r ad bd
  intro S sd sA
  by_cases z : S = []
  · simp [z]
  by_cases hq : S.length ≤ q
  · obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp
      (by rw [List.length_pos_iff]; exact z)
    have sub : Hall.neighbors r [a] B ⊆ Hall.neighbors r S B := by
      intro x hx
      obtain ⟨xb, b, ba, hb⟩ := (Hall.mem_neighbors r).mp hx
      have e := List.mem_singleton.mp ba
      exact (Hall.mem_neighbors r).mpr ⟨xb, b, e.symm ▸ ha, hb⟩
    exact Nat.le_trans hq (Nat.le_trans (outlet a (sA ha))
      ((Hall.neighbors_nodup r [a] bd).length_le_of_subset sub))
  have fill : B ⊆ Hall.neighbors r S B := by
    intro b hb
    apply Classical.byContradiction
    intro hn
    let W := Hall.neighbors (fun y x => r x y) [b] A
    have sub : W ⊆ Hall.without A S := by
      intro a ha
      obtain ⟨aA, y, hy, rr⟩ := (Hall.mem_neighbors (fun y x => r x y)).mp ha
      have e : y=b := List.mem_singleton.mp hy
      subst y
      apply Hall.mem_without.mpr
      exact ⟨aA, fun hh => hn ((Hall.mem_neighbors r).mpr ⟨hb,a,hh,rr⟩)⟩
    have len := ((Hall.neighbors_nodup _ [b] ad).length_le_of_subset sub)
    have rest := Hall.length_without ad sd sA
    change W.length ≤ (Hall.without A S).length at len
    have count := inlet b hb
    change q ≤ W.length at count
    omega
  have len := bd.length_le_of_subset fill
  have sl := sd.length_le_of_subset sA
  omega

omit [DecidableEq α] in
/-- Apply finite Cauchy to the actual support of a measured incidence
load. This lower bound takes its first and second moments on the
very same list, not an assumed density for its neighbors. -/
theorem support_of_moments {Z : List α} (load : α → Rat)
    (floor cap : Rat) (floor_nonneg : 0 ≤ floor) (cap_nonneg : 0 ≤ cap)
    (threshold : Nat) (first : floor ≤ (Z.map load).sum)
    (second : (Z.map fun z => load z * load z).sum ≤ cap)
    (strict : (threshold : Rat) * cap < floor * floor) :
    threshold < Z.length := by
  have sq1 := Rat.mul_le_mul_of_nonneg_left first floor_nonneg
  have sq2 := Rat.mul_le_mul_of_nonneg_right first
    (Rat.le_trans floor_nonneg first)
  have sq : floor * floor ≤ (Z.map load).sum * (Z.map load).sum :=
    Rat.le_trans sq1 sq2
  have c := Nibble.rat_cauchy Z load
  have b := Rat.mul_le_mul_of_nonneg_left second (Rat.natCast_nonneg (a := Z.length))
  apply Classical.byContradiction
  intro h'
  have h : Z.length ≤ threshold := by omega
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) cap_nonneg
  exact (Rat.not_lt.mpr (Rat.le_trans sq (Rat.le_trans c (Rat.le_trans b d)))) strict

end ParityHall
end BHPT.PathCase
