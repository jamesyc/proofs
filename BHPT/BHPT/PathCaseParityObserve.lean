module
public import BHPT.PathCaseParityReads

@[expose] public section

/-! One common orientation is chosen for the three genuine prelisted
inventories. The row and overlap statements are normalized with the
same full host order, not with the number of eligible records. -/

namespace BHPT.PathCase.ParityOrientation
open Coins SmallCore

variable {v g : Nat}
variable (L : LeafRoster v g) (H : Graph v)

inductive Row (v w : Nat)
  | incoming (x : Fin v)
  | single (a : Fin w)
  | overlap (a b : Fin w)

def rowList : List (Row v L.count) :=
  (List.finRange v).map Row.incoming ++ (List.finRange L.count).map Row.single ++
  (List.finRange L.count).flatMap (fun a => (List.finRange L.count).map (Row.overlap a))

@[simp] theorem rowList_length : (rowList L).length = v+L.count+L.count^2 := by
  simp [rowList,List.length_flatMap,Nat.pow_two,Nat.add_assoc,DegreeLedger.sum_map_const]

theorem all_rows (t : Row v L.count) : t∈rowList L := by
  cases t with
  | incoming x => simp [rowList]
  | single a =>
    unfold rowList
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩))
  | overlap a b =>
    unfold rowList
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩⟩)

noncomputable def inventory : Row v L.count → List (List (RealLeafEdge v))
  | .incoming x => headInventory L H x
  | .single a => tipInventory L H a
  | .overlap a b => if L.apart a b then jointInventory L H a b else []

theorem length_inventory (b : Nat) (c : L.count≤b*v) (b0 : 0<b) (t : Row v L.count) :
    (inventory L H t).length≤b*v := by
  cases t with
  | incoming x =>
    simp only [inventory,headInventory,heads,List.length_map,List.length_attach]
    exact Nat.le_trans (List.length_filter_le ..) (by simpa only [List.length_finRange] using c)
  | single a =>
    simp only [inventory,tipInventory,tips,List.length_map,List.length_attach]
    exact Nat.le_trans (List.length_filter_le ..)
      (by rw [List.length_finRange]; exact Nat.le_mul_of_pos_left v b0)
  | overlap a a' =>
    by_cases h : L.apart a a'
    · simp only [inventory,h,ite_true,jointInventory,joints,List.length_map,List.length_attach]
      exact Nat.le_trans (List.length_filter_le ..)
        (by rw [List.length_finRange]; exact Nat.le_mul_of_pos_left v b0)
    · simp [inventory,h]

theorem inventory_stock (t : Row v L.count) (A : List (RealLeafEdge v)) (h : A∈inventory L H t) :
    A.map RealLeafEdge.image ⊆ H.edges := by
  cases t with
  | incoming x =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    simp [arrow_mem]
  | single a =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp [arrow_mem]
  | overlap a b =>
    by_cases q : L.apart a b
    · simp only [inventory,q,ite_true] at h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      simp [arrow_mem]
    · simp [inventory,q] at h

theorem inventory_distinct (t : Row v L.count) (A : List (RealLeafEdge v)) (h : A∈inventory L H t) :
    (A.map RealLeafEdge.image).Nodup := by
  cases t with
  | incoming x =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    simp
  | single a =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp
  | overlap a b =>
    by_cases q : L.apart a b
    · exact joint_distinct L H a b q A (by simpa [inventory,q] using h)
    · simp [inventory,q] at h

theorem inventory_rank (t : Row v L.count) (A : List (RealLeafEdge v)) (h : A∈inventory L H t) :
    A.length≤2 := by
  cases t with
  | incoming x =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    simp
  | single a =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    simp
  | overlap a b =>
    by_cases q : L.apart a b
    · simp only [inventory,q,ite_true] at h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      simp
    · simp [inventory,q] at h

theorem inventory_reads (b : Nat) (b1 : 1≤b) (cap : ∀ y, L.parentCount y≤b)
    (N : Nat) (t : Row v L.count) (e : Edge v) :
    ((observation N (inventory L H t)).filter (·.inspects e)).length≤b := by
  cases t with
  | incoming x => exact head_reads L H N x e b cap
  | single a => exact Nat.le_trans (tip_reads L H N a e) b1
  | overlap a a' =>
    by_cases q : L.apart a a'
    · simpa [inventory,q] using (Nat.le_trans (joint_reads L H N a a' e) b1)
    · simp [inventory,q,observation]

def shift (n : Nat) (expected actual : Nat) (r : Rat) : Rat :=
  ((actual:Rat)-(expected:Rat)*r)*(n:Rat)⁻¹

def scaledForecast (n : Nat) (r : Rat) (W : List α) : Rat :=
  (W.length:Rat)*(n:Rat)⁻¹*r

private theorem endpoint_row_forecast (n : Nat) (W : List α) (f : α → RealLeafEdge v) :
    ((W.map fun a => [f a]).map (fun A => (n:Rat)⁻¹*(1/2:Rat)^A.length)).sum =
      scaledForecast n (1/2) W := by
  simp only [List.map_map,Function.comp_def,List.length_cons,List.length_nil,Nat.zero_add,Rat.pow_one,rat_sum_const,scaledForecast]
  exact (Rat.mul_assoc _ _ _).symm

private theorem pair_row_forecast (n : Nat) (W : List α) (f g : α→RealLeafEdge v) :
    ((W.map fun a => [f a,g a]).map (fun A => (n:Rat)⁻¹*(1/2:Rat)^A.length)).sum =
      scaledForecast n ((1/2:Rat)^2) W := by
  simp only [List.map_map,Function.comp_def,List.length_cons,List.length_nil,Nat.zero_add,rat_sum_const,scaledForecast]
  exact (Rat.mul_assoc _ _ _).symm

theorem incoming_forecast (x : Fin v) :
    ((headInventory L H x).map (fun A => (v:Rat)⁻¹*(1/2:Rat)^A.length)).sum =
      scaledForecast v (1/2) (heads L H x) := by
  unfold headInventory
  rw [endpoint_row_forecast]
  simp [scaledForecast]

theorem single_forecast (a : Fin L.count) :
    ((tipInventory L H a).map (fun A => (v:Rat)⁻¹*(1/2:Rat)^A.length)).sum =
      scaledForecast v (1/2) (tips L H a) := by
  unfold tipInventory
  rw [endpoint_row_forecast]
  simp [scaledForecast]

theorem overlap_forecast (a b : Fin L.count) :
    ((jointInventory L H a b).map (fun A => (v:Rat)⁻¹*(1/2:Rat)^A.length)).sum =
      scaledForecast v ((1/2:Rat)^2) (joints L H a b) := by
  unfold jointInventory
  rw [pair_row_forecast]
  simp [scaledForecast]

private theorem division_difference (a b r : Rat) (v : Nat) :
    a*(v:Rat)⁻¹-b*(v:Rat)⁻¹*r=(a-b*r)*(v:Rat)⁻¹ := by
  rw [Rat.sub_eq_add_neg,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]
  congr 1
  congr 1
  grind

def Close (z q : Rat) : Prop := -z<q ∧ q<z

structure Observed (z : Rat) (ω : Edge v→Bool) : Prop where
  incoming : ∀ x, Close z (shift v (heads L H x).length
    (Hall.neighbors (L.permissible H ω) [x] (List.finRange L.count)).length (1/2))
  single : ∀ a, Close z (shift v (tips L H a).length
    (Hall.neighbors (fun a x => L.permissible H ω x a) [a] (List.finRange v)).length (1/2))
  overlap : ∀ a b, L.apart a b → Close z (shift v (joints L H a b).length
    ((List.finRange v).filter fun x => decide (L.permissible H ω x a ∧ L.permissible H ω x b)).length ((1/2:Rat)^2))

/-- Existence of a good orientation follows from actual prelists
using only a cap on the number of parity leaves with one parent.
All true rows are provided under the same orientation. -/
theorem observe_real (K b P : Nat) (z : Rat) (z0 : 0<z) (big : sidesCutoff K 2 b z≤v)
    (roster : L.count≤b*v) (b0 : 0<b) (P0 : 0<P) (cap : ∀ y, L.parentCount y≤P)
    (read : P≤(AtomPrep.PinMerge.sampleScale v)^2) (testsize : v+L.count+L.count^2≤v^K) :
    ∃ ω∈outcomes H.edges, Observed L H z ω := by
  obtain ⟨ω,hω,J⟩ := choose H (rowList L) (inventory L H)
    K 2 b z z0 big (by simpa only [rowList_length] using testsize)
    (fun t _ => length_inventory L H b roster b0 t)
    (fun t _ => inventory_stock L H t)
    (fun t _ => inventory_distinct L H t)
    (fun t _ => inventory_rank L H t)
    (fun t _ e _ => Nat.le_trans (inventory_reads L H P P0 cap v t e) read)
  refine ⟨ω,hω,⟨?_,?_,?_⟩⟩
  · intro x
    have q := J (.incoming x) (all_rows L _)
    simp only [inventory,recordScore,incoming_forecast,head_count,scaledForecast,division_difference,shift,Close] at q ⊢
    exact q
  · intro a
    have q := J (.single a) (all_rows L _)
    simp only [inventory,recordScore,single_forecast,tip_count,scaledForecast,division_difference,shift,Close] at q ⊢
    exact q
  · intro a b apart
    have q := J (.overlap a b) (all_rows L _)
    simp only [inventory,apart,ite_true,recordScore,overlap_forecast,joint_count,scaledForecast,
      division_difference,shift,Close] at q ⊢
    exact q

end BHPT.PathCase.ParityOrientation
