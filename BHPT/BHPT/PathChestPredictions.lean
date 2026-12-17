module
public import BHPT.PathChestSweep

@[expose] public section

/-! Deterministic consequences of the common experiment. The
extra poles see the pre-round graph, as required for the later
bipartite matching, and not a resampled inner graph. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b : Nat} {v : Data b} {Z L : List (Fin b)} {F : List (Site b)}
  {u w : Site b} {c : Role} {D : List (Trio b)} {ε g d : Rat}

theorem near_small {x y r : Rat} (a : Small r (x-y)) : Near x y r := by
  rcases a with ⟨h,k⟩;constructor <;> grind

theorem limited (E : ArcStock b) (c : Role) (L : List (Fin b)) (F : List (Site b)) :
    neighbours E c L F ≤ mass L := Rat.natCast_le_natCast.mpr List.countP_le_length

theorem focus_identity (v : Data b) (c : Role) (u : Site b) (F : List (Site b)) :
    neighbours v.E c (focus v c F) [u] = neighbours v.E c v.I (u::F) := by
  simp only [neighbours,focus,List.countP_filter,canSee,List.all_cons,List.all_nil,
    Bool.and_true]
  rfl

theorem Sweep.lone (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ)
    (h : c ≠ u.1) (hu : u ∈ sites (domain v)) (sel : L ∈ samples v Z)
    (cross : ∀ x ∈ L, Straddles v u x) :
    neighbours (residual v.E D) c L [u] ≤ v.ρ*mass L + (ε+mass L*g) := by
  have k := (near_small (a.one c u hu h L sel cross)).up
  exact Rat.le_trans k (Rat.add_le_add_right.mpr
    (Rat.mul_le_mul_of_nonneg_left (limited v.E c L [u]) rate))

theorem Sweep.shared (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) (hu : u ∈ sites v.O) (hw : w ∈ sites v.O)
    (h : c ≠ u.1) (h' : c ≠ w.1) (ne : u ≠ w) :
    neighbours (residual v.E D) c v.I [u,w] ≤
      v.ρ*v.ρ*mass v.I + (ε+mass v.I*(2*g)) := by
  have k := (near_small (a.two c u hu w hw h h' ne)).up
  exact Rat.le_trans k (Rat.add_le_add_right.mpr
    (Rat.mul_le_mul_of_nonneg_left (limited v.E c v.I [u,w]) (Rat.mul_nonneg rate rate)))

theorem Sweep.corners (a : Sweep v Z ε g D) (rate : 0 ≤ v.ρ) (reg : Regular v.E (domain v) v.I v.p d)
    (hu : u ∈ sites v.O) (hw : w ∈ sites v.O)
    (h : c ≠ u.1) (h' : c ≠ w.1) (ne : u.2 ≠ w.2) :
    Near (neighbours (residual v.E D) c v.I [u,w]) (v.ρ*v.ρ*(v.p^2*mass v.I))
      (ε+mass v.I*(2*g)+v.ρ*v.ρ*(d*mass v.I)) := by
  have p : Admissible c [u,w] := by simp [Admissible,h,h',ne]
  have sub : sites v.O ⊆ sites (domain v) := sub_sites (List.subset_append_right ..)
  have q := reg c [u,w] p (by simp [sub hu,sub hw])
  have k := a.two c u hu w hw h h' (fun e => ne (congrArg Prod.snd e))
  exact (near_small k).combine (q.scale (p:=v.ρ*v.ρ) (Rat.mul_nonneg rate rate))

theorem Sweep.masked (a : Sweep v Z ε g D) (reg : Regular v.E (domain v) v.I v.p d)
    (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g) (hu : u ∈ sites v.O)
    (small : F.length ≤ 2) (use : Admissible c (u::F)) (sub : F ⊆ sites (domain v)) :
    Near (neighbours (residual v.E D) c (focus v c F) [u])
      (v.ρ*(v.p^(F.length+1)*mass v.I)) (ε+mass v.I*g+v.ρ*(d*mass v.I)) := by
  have ok := (sub_sites (M:=domain v) (List.subset_append_right v.I v.O)) hu
  have ne := use.2.2 _ (List.mem_cons_self ..)
  have focusOn : ∀ x ∈ focus v c F, Straddles v u x :=
    fun _ hx => .inl ⟨(List.mem_filter.mp hx).1,at_site.mp hu⟩
  have k := near_small (a.one c u ok ne _ (focus_mem v Z c small sub) focusOn)
  rw [focus_identity] at k
  have p := reg c (u::F) use (List.cons_subset.mpr ⟨ok,sub⟩)
  have n : mass (focus v c F) ≤ mass v.I := Rat.natCast_le_natCast.mpr
    (List.length_filter_le _ _)
  exact (k.grow (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_right n g0))).combine (p.scale rate)

end BHPT.PathCase.Engine.Round
