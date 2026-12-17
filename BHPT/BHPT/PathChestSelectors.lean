module
public import BHPT.PathChestForkCounts

@[expose] public section

/-! Test every outer/inner degree, the vertices of the protected
next inner class, all sets cut out by up to two further neighbours,
and both kinds of two-centre vacancy intersection. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b : Nat} {v : Data b} {Z L : List (Fin b)} {u w : Site b} {c : Role}

def domain (v : Data b) := v.I ++ v.O

def focus (v : Data b) (d : Role) (F : List (Site b)) :=
  v.I.filter (canSee v.E d F)

def samples (v : Data b) (Z : List (Fin b)) :=
  [v.I,v.O,Z] ++
    (grid colours (ShortWords.words (sites (domain v)) 2)).map (fun q => focus v q.1 q.2)

theorem left_sample (v : Data b) (Z) : v.I ∈ samples v Z := by simp [samples]
theorem right_sample (v : Data b) (Z) : v.O ∈ samples v Z := by simp [samples]
theorem next_sample (v : Data b) (Z) : Z ∈ samples v Z := by simp [samples]

theorem focus_mem (v : Data b) (Z) (d : Role) {F : List (Site b)}
    (size : F.length ≤ 2) (mem : F ⊆ sites (domain v)) :
    focus v d F ∈ samples v Z :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),grid_mem.mpr ⟨colours_all d,
    (ShortWords.mem_words _ _ _).mpr ⟨size,mem⟩⟩,rfl⟩)

theorem sample_safe (s : Split v) (z : Z.Nodup) (sub : Z ⊆ v.I) (h : L ∈ samples v Z) :
    L.Nodup ∧ L ⊆ domain v := by
  have a := List.nodup_append.mp s.simple
  have p : v.I ⊆ domain v := List.subset_append_left ..
  have q : v.O ⊆ domain v := List.subset_append_right ..
  rcases List.mem_append.mp h with h|h
  · simp at h
    rcases h with rfl|rfl|rfl
    · exact ⟨a.1,p⟩
    · exact ⟨a.2.1,q⟩
    · exact ⟨z,List.Subset.trans sub p⟩
  · obtain ⟨⟨d,F⟩,_,rfl⟩ := List.mem_map.mp h
    exact ⟨a.1.filter _,fun _ hx => p (List.mem_filter.mp hx).1⟩

def all_stars (v : Data b) (Z : List (Fin b)) :=
  (grid colours (grid (sites (domain v)) (samples v Z))).map fun q =>
    if q.1 ≠ q.2.1.1 then star v.E q.1 q.2.1 q.2.2 else []

def all_forks (v : Data b) :=
  (grid colours (grid (sites (domain v)) (sites (domain v)))).map fun q =>
    if q.1 ≠ q.2.1.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2
    then fork v.E q.1 q.2.1 q.2.2 v.I else []

theorem in_stars (h : c ≠ u.1) (hu : u ∈ sites (domain v)) (sel : L ∈ samples v Z) :
    star v.E c u L ∈ all_stars v Z :=
  List.mem_map.mpr ⟨(c,u,L),grid_mem.mpr ⟨colours_all c,grid_mem.mpr ⟨hu,sel⟩⟩,
    ite_eq_left h⟩

theorem in_forks (h : c ≠ u.1) (g : c ≠ w.1) (ne : u ≠ w)
    (hu : u ∈ sites (domain v)) (hw : w ∈ sites (domain v)) :
    fork v.E c u w v.I ∈ all_forks v :=
  List.mem_map.mpr ⟨(c,u,w),grid_mem.mpr ⟨colours_all c,grid_mem.mpr ⟨hu,hw⟩⟩,
    ite_eq_left ⟨h,g,ne⟩⟩

theorem clean_none (M : List (Fin b)) : Clean M [] := by
  constructor <;> simp [keys]

theorem stars_ok (s : Split v) (z : Z.Nodup) (sub : Z ⊆ v.I) {q} (hq : q ∈ all_stars v Z) :
    Clean (domain v) q := by
  obtain ⟨⟨c,u,L⟩,mem,rfl⟩ := List.mem_map.mp hq
  have pair := grid_mem.mp (grid_mem.mp mem).2
  have r := sample_safe s z sub pair.2
  split
  · next h => exact star_clean v.E r.1 r.2 h pair.1
  · exact clean_none _

theorem forks_ok (s : Split v) {q} (hq : q ∈ all_forks v) : Clean (domain v) q := by
  obtain ⟨⟨c,u,w⟩,mem,rfl⟩ := List.mem_map.mp hq
  have pair := grid_mem.mp (grid_mem.mp mem).2
  split
  · next h =>
      exact fork_clean v.E (List.nodup_append.mp s.simple).1 (List.subset_append_left ..)
        h.1 h.2.1 h.2.2 pair.1 pair.2
  · exact clean_none _

end BHPT.PathCase.Engine.Round
