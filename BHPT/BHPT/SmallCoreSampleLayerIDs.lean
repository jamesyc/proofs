module
public import BHPT.SmallCoreSampleReserve

@[expose] public section

/-! Reindex the actual regular reserve and matching layers back to
the original pending-leaf IDs. Spending one layer cannot reuse IDs
in another layer or any previously paid ticket. -/
namespace BHPT.SmallCore.SampleFactorial.Tickets
open SafePairs
variable {F : Family b} {H : Graph b} (P : MultiLeaf.Frames F H)
variable {spent : List (Copy P)} {k : Nat}

def originalReserveIDs (R : (residualGraph P spent).Reserve k) : List (Copy P) :=
  R.factor.copies.map (residualIDs P spent).get

def originalLayerID (R : (residualGraph P spent).Reserve k) (c : Fin R.factor.copies.length) :
    Copy P := (residualIDs P spent).get (R.factor.copies.get c)

def originalLayers (R : (residualGraph P spent).Reserve k) : List (List (Copy P)) :=
  R.layers.matching.map (fun L => L.map (originalLayerID P R))

theorem original_ids_nodup (R : (residualGraph P spent).Reserve k) : (originalReserveIDs P R).Nodup := by
  apply List.pairwise_map.mpr
  exact R.factor.unique.imp (fun ne same => ne (Fin.ext
    ((residual_ids_nodup P spent).eq_of_getElem_eq _ _ same)))

theorem original_ids_fresh (R : (residualGraph P spent).Reserve k) (c : Copy P)
    (inR : c∈originalReserveIDs P R) : c∉spent := by
  obtain ⟨j,_,eq⟩ := List.mem_map.mp inR
  exact (residual_id_iff P).mp (eq ▸ List.get_mem _ j)

theorem original_layers_count (R : (residualGraph P spent).Reserve k) :
    (originalLayers P R).length=k := by rw [originalLayers,List.length_map,R.layers.number]

private theorem flatten_map_comm (L : List (List α)) (f : α→β) :
    (L.map (fun U => U.map f)).flatten=L.flatten.map f := by
  induction L with
  | nil => rfl
  | cons U L ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

theorem original_layers_partition (R : (residualGraph P spent).Reserve k) :
    (originalLayers P R).flatten.Perm (originalReserveIDs P R) := by
  unfold originalLayers
  rw [flatten_map_comm]
  have all := R.layers.partitions.map (originalLayerID P R)
  have eq : (List.finRange R.factor.copies.length).map (originalLayerID P R)=originalReserveIDs P R := by
    have enum : (List.finRange R.factor.copies.length).map R.factor.copies.get=R.factor.copies := by
      apply List.ext_getElem
      · simp
      · intro i a c
        simp
    calc
      _=((List.finRange R.factor.copies.length).map R.factor.copies.get).map (residualIDs P spent).get := by
        rw [List.map_map]
        rfl
      _=_ := by rw [enum]; rfl
  rwa [eq] at all

theorem original_layers_disjoint (R : (residualGraph P spent).Reserve k) :
    (originalLayers P R).flatten.Nodup :=
  (original_layers_partition P R).symm.nodup (original_ids_nodup P R)

theorem original_layers_once (R : (residualGraph P spent).Reserve k) (L : List (Copy P))
    (lm : L∈originalLayers P R) :
    (∀ i,(bucket L (MultiLeaf.copies P).left i).length=1) ∧
      (∀ x,(bucket L (MultiLeaf.copies P).right x).length=1) := by
  obtain ⟨Q,qm,rfl⟩ := List.mem_map.mp lm
  constructor
  · intro i
    rw [BipartiteCopies.mapped_bucket]
    exact R.layers.leftOnce Q qm i
  · intro x
    rw [BipartiteCopies.mapped_bucket]
    exact R.layers.rightOnce Q qm x

end BHPT.SmallCore.SampleFactorial.Tickets
