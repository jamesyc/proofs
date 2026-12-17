module
public import BHPT.PathChestReadings

@[expose] public section

/-! Syntactic sufficient conditions on a native list of readings.
No condition on randomness, degree or codegree is passed to users. -/
namespace BHPT.PathCase.Engine.Round
open Linear Nibble Binary
variable {b v m : Nat} {M : List (Fin b)} {T : Check b}

def keys (T : Check b) := T.flatMap (fun u => u.map Cue.edge)

structure Clean (M : List (Fin b)) (T : Check b) : Prop where
  terms : T.length ≤ M.length
  shape : ∀ u ∈ T, u.length ≤ 2
  simple : (keys T).Nodup
  safe : keys T ⊆ board M

def ids (W : ProductTest v m) := W.flatMap (fun u => u.map Factor.site)

theorem ids_eq (B : Book b) (T : Check b) :
    ids (watch B T) = (keys T).map B.stamp := by
  simp only [ids,watch,List.flatMap_map,List.map_map,keys,List.map_flatMap,
    Function.comp_def,Cue.factor]

theorem ids_simple (B : Book b) (h : Clean B.M T) : (ids (watch B T)).Nodup := by
  rw [ids_eq]
  exact nodup_key h.simple (fun _ hx _ _ eq => B.stamp_eq (h.safe hx) eq)

theorem occurrence {W : ProductTest v m} {u : List (Factor v m)} {f : Factor v m}
    (hu : u ∈ W) (hf : f ∈ u) : f.site ∈ ids W :=
  List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hf⟩

theorem used_id {u : List (Factor v m)} {x : Fin v} :
    hasSite u x = true ↔ x ∈ u.map Factor.site := by
  simp only [hasSite,List.any_eq_true,decide_eq_true_eq,List.mem_map]

theorem one_read (W : ProductTest v m) (h : (ids W).Nodup) (x : Fin v) :
    count W (fun t => hasSite t x) ≤ 1 := by
  induction W with
  | nil => exact Nat.zero_le _
  | cons u W ih =>
    rw [ids,List.flatMap_cons] at h
    have d := List.nodup_append.mp h
    rw [count,List.filter_cons]
    by_cases z : hasSite u x
    · have eq : W.filter (fun t => hasSite t x) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t ht
        obtain ⟨mem,q⟩ := List.mem_filter.mp ht
        exact d.2.2 _ (used_id.mp z) _
          (List.mem_flatMap.mpr ⟨t,mem,used_id.mp q⟩) rfl
      rw [ite_eq_left z,eq]
      exact Nat.le_refl _
    · rw [ite_eq_right z]
      exact ih d.2.1

theorem clean_factor (B : Book b) (cap : ∀ x, rowStock (initial B.net) x B.price ≤ 1)
    (h : Clean B.M T) {u : List (Factor B.resources B.bids)} {f}
    (hu : u ∈ watch B T) (hf : f ∈ u) :
    f.Boxed 1 ∧ f.ref = originalObservation B.net B.price f := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
  have e := h.safe (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem hq⟩)
  exact ⟨Cue.unit_box B cap q e,Cue.forecast_eq B q e⟩

theorem clean_length {B : Book b} (t : Clean B.M T) {u}
    (h : u ∈ watch B T) : u.length ≤ 2 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [List.length_map]
  exact t.shape _ hv

theorem clean_support (B : Book b) (t : Clean B.M T) :
    (ids (watch B T)).length ≤ B.M.length*2 := by
  have a := flatMap_length_bound (watch B T) (fun u => u.map Factor.site) 2
    (fun u hu => by rw [List.length_map]; exact clean_length (B:=B) t hu)
  rw [watch,List.length_map] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right 2 t.terms)

theorem clean_terms (B : Book b) (t : Clean B.M T) :
    (watch B T).length ≤ B.M.length := by
  rw [watch,List.length_map]
  exact t.terms

end BHPT.PathCase.Engine.Round
