module
public import BHPT.SmallCoreSettledBlock
public import BHPT.SmallCoreSampleLayerIDs

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs BlockEligibility SampleFactorial.Tickets

/-- A literal ID in a disjoint table has exactly one layer index,
even when some rows are empty. -/
theorem layer_index {L : List (List α)} (nd : L.flatten.Nodup)
    {i j : Fin L.length} {e : α} (u : e∈L.get i) (v : e∈L.get j) : i=j := by
  have dis := List.pairwise_iff_getElem.mp (List.pairwise_flatten.mp nd).2
  by_cases lt : i.val<j.val
  · exact False.elim (dis _ _ i.isLt j.isLt lt e u e v rfl)
  by_cases gt : j.val<i.val
  · exact False.elim (dis _ _ j.isLt i.isLt gt e v e u rfl)
  exact Fin.ext (by omega)

theorem row_unique {L : List (List α)} (nd : L.flatten.Nodup)
    {A B : List α} (am : A∈L) (bm : B∈L) {e : α} (u : e∈A) (v : e∈B) : A=B := by
  obtain ⟨i,rfl⟩ := List.get_of_mem am
  obtain ⟨j,rfl⟩ := List.get_of_mem bm
  exact congrArg L.get (layer_index nd u v)

private theorem only {U : List α} (one : U.length=1) {x y : α}
    (u : x∈U) (v : y∈U) : x=y := by
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp one
  exact (List.mem_singleton.mp u).trans (List.mem_singleton.mp v).symm

private theorem single {α γ : Type} [DecidableEq γ] {U : List α} {f : α→γ} {x : γ}
    (h : (bucket U f x).length=1) : ∃ e,e∈U ∧ f e=x := by
  obtain ⟨e,E⟩ := List.length_eq_one_iff.mp h
  exact ⟨e,(mem_bucket U f x e).mp (by rw [E];simp)⟩

namespace Table
variable {F : Family b} {δ : Rat} (B : SettledBlock F δ)

noncomputable abbrev rows := originalLayers B.core.frames B.factor
abbrev ID := Copy B.core.frames

noncomputable def layer (j : Fin (reserveSize (exactMean F))) :=
  (rows B).get (Fin.cast (original_layers_count _ B.factor).symm j)

theorem layer_mem (j : Fin (reserveSize (exactMean F))) : layer B j ∈ rows B := List.get_mem _ _

theorem layer_at (j : Fin (reserveSize (exactMean F))) (x : Fin b) :
    ∃ e,e∈layer B j ∧ (MultiLeaf.copies B.core.frames).right e=x :=
  single ((original_layers_once _ B.factor _ (layer_mem B j)).2 x)

noncomputable def ticket (j : Fin (reserveSize (exactMean F))) (x : Fin b) : ID B :=
  Classical.choose (layer_at B j x)

theorem placed (j : Fin (reserveSize (exactMean F))) (x : Fin b) :
    ticket B j x∈layer B j ∧ (MultiLeaf.copies B.core.frames).right (ticket B j x)=x :=
  Classical.choose_spec (layer_at B j x)

theorem fresh (j : Fin (reserveSize (exactMean F))) (x : Fin b) :
    ticket B j x∉B.paid.map Prod.fst := by
  apply original_ids_fresh _ B.factor
  exact (original_layers_partition _ B.factor).mem_iff.mp
    (List.mem_flatten_of_mem (layer_mem B j) (placed B j x).1)

theorem distinct {j k : Fin (reserveSize (exactMean F))} {x y : Fin b}
    (eq : ticket B j x=ticket B k y) : j=k ∧ x=y := by
  have left := (placed B j x).1
  rw [eq] at left
  have key := layer_index (original_layers_disjoint _ B.factor)
    (i:=Fin.cast (original_layers_count _ B.factor).symm j)
    (j:=Fin.cast (original_layers_count _ B.factor).symm k) left (placed B k y).1
  have value := congrArg Fin.val key
  refine ⟨Fin.ext value,?_⟩
  exact (placed B j x).2.symm.trans
    ((congrArg (MultiLeaf.copies B.core.frames).right eq).trans (placed B k y).2)

theorem guest_once {j : Fin (reserveSize (exactMean F))} {x y : Fin b}
    (eq : (MultiLeaf.copies B.core.frames).left (ticket B j x)=
          (MultiLeaf.copies B.core.frames).left (ticket B j y)) : x=y := by
  have first := (original_layers_once _ B.factor _ (layer_mem B j)).1
  have same := only (first _) ((mem_bucket _ _ _ _).mpr ⟨(placed B j x).1,eq⟩)
    ((mem_bucket _ _ _ _).mpr ⟨(placed B j y).1,rfl⟩)
  exact (distinct B same).2

theorem guest_paid (j : Fin (reserveSize (exactMean F))) (i : Fin b) :
    ∃ x,(MultiLeaf.copies B.core.frames).left (ticket B j x)=i := by
  obtain ⟨e,em,eid⟩ := single ((original_layers_once _ B.factor _ (layer_mem B j)).1 i)
  let x := (MultiLeaf.copies B.core.frames).right e
  have same := only ((original_layers_once _ B.factor _ (layer_mem B j)).2 x)
    ((mem_bucket _ _ _ _).mpr (placed B j x)) ((mem_bucket _ _ _ _).mpr ⟨em,rfl⟩)
  exact ⟨x,(congrArg (MultiLeaf.copies B.core.frames).left same).trans eid⟩

end Table
end BHPT.SmallCore.Regular
