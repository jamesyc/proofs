module
public import BHPT.SmallCoreOwnerCommon

@[expose] public section

/-! An actual diffuse-block owner graph, obtained from the finite
adaptive process with a closed numerical local threshold. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BipartiteCopies

def ownerNeighbors (tr : List (Fin a)) (b : Nat) (o : Fin a) : List (Fin b) :=
  (List.finRange b).filter fun x => decide (o∈row tr x)

/-- Distinct hosts using an owner charge distinct original draw
positions, so the cap on the process is the actual graph degree cap. -/
theorem ownerNeighbors_le {tr : List (Fin a)} (size : tr.length=8*b) (o : Fin a) :
    (ownerNeighbors tr b o).length≤degree tr o := by
  classical
  let X := ownerNeighbors tr b o
  have chooseSlot (x : {x // x∈X}) :
      ∃ j : Fin 8,rowAt tr size x.val j=o := by
    have mem := of_decide_eq_true (List.mem_filter.mp x.property).2
    obtain ⟨j,h⟩ := List.mem_iff_get.mp mem
    have q : j.val<8 := by rw [←row_length size x.val]; exact j.isLt
    exact ⟨⟨j.val,q⟩,h⟩
  let slot (x : {x // x∈X}) := Classical.choose (chooseSlot x)
  let index (x : {x // x∈X}) : Fin tr.length := ⟨8*x.val.val+(slot x).val,by
    have a := x.val.isLt
    have c := (slot x).isLt
    omega⟩
  have sourceND : X.Nodup := (List.nodup_finRange _).filter _
  have subNd : X.attach.Nodup := by
    have original : (X.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
    exact List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) original
  have distinct : (X.attach.map index).Nodup := by
    apply List.pairwise_map.mpr
    apply subNd.imp
    intro x y neq eq
    apply neq
    apply Subtype.ext
    apply Fin.ext
    have a := congrArg (fun i : Fin tr.length => i.val) eq
    change 8*x.val.val+(slot x).val=8*y.val.val+(slot y).val at a
    have hx := (slot x).isLt
    have hy := (slot y).isLt
    omega
  have sub : X.attach.map index⊆bucket (List.finRange tr.length) tr.get o := by
    intro i mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    apply (mem_bucket ..).mpr
    refine ⟨List.mem_finRange _,?_⟩
    have matchAt := Classical.choose_spec (chooseSlot x)
    change rowAt tr size x.val (slot x)=o at matchAt
    rw [rowAt_original] at matchAt
    exact matchAt
  have cnt := distinct.length_le_of_subset sub
  rw [List.length_map,List.length_attach] at cnt
  have eq : (List.finRange tr.length).map tr.get=tr := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  have parts : (bucket (List.finRange tr.length) tr.get o).length=degree tr o := by
    have h := mapped_bucket tr.get id (List.finRange tr.length) o
    rw [eq] at h
    exact h.symm
  rw [parts] at cnt
  exact cnt

structure OwnerDesign (b : Nat) where
  trace : List (Fin (b/100))
  exactLength : trace.length=8*b
  cappedRun : LegalTrace [] trace
  eight : ∀ x : Fin b, (row trace x).length=8
  distinct : ∀ x : Fin b, (row trace x).Nodup
  capacity : ∀ o,(ownerNeighbors trace b o).length≤2000
  codegree : ∀ {x y : Fin b},x≠y→commonCount trace x y≤2
  expands : ∀ X : List (Fin b),X.Nodup→expansionCeiling*X.length≤b→
    3*X.length≤(neighborSet trace X).length

/-- One concrete simultaneous realization of all conditions in the
diffuse owner preassignment, for the explicit owner cutoff. -/
theorem owner_design (b : Nat) (bMin : ownerCutoff≤b) : Nonempty (OwnerDesign b) := by
  have start : 10000≤b := by unfold ownerCutoff at bMin; omega
  let R := run b start (8*b) [] (by simp)
  have enough : R.enough (b/200) := run_enough b start _ _ _
  let bad := fun tr : List (Fin (b/100)) => allExpansionScore tr b+tripleScore tr b
  have S := allExpansionBound b bMin enough
  have T := tripleScore_bound b bMin enough
  have badSmall : R.mean bad<1 := by
    unfold bad
    rw [ForestRun.mean_add]
    have strict : (2:Rat)/(probabilityBase:Rat)+(1:Rat)/10000<1 := by decide +kernel
    grind
  obtain ⟨tr,live,h⟩ := R.exists_below bad 1 badSmall
  have legal : LegalTrace [] tr := reached_legal b start _ _ _ tr live
  have size : tr.length=8*b := reached_length live
  have expLess : allExpansionScore tr b<1 := by
    have good := tripleScore_nonneg tr b
    change allExpansionScore tr b+tripleScore tr b<1 at h
    grind
  have tripleLess : tripleScore tr b<1 := by
    have good := allExpansion_nonneg tr b
    change allExpansionScore tr b+tripleScore tr b<1 at h
    grind
  refine ⟨⟨tr,size,legal,row_length size,row_nodup legal,?_,?_,?_⟩⟩
  · intro o
    have cap := legal.degree_bounded (by intro z; change 0≤2000; decide) o
    exact Nat.le_trans (ownerNeighbors_le size o) cap
  · intro x y ne
    exact score_enforces_common size legal tripleLess x y ne
  · intro X nd small
    exact score_enforces_expansion size expLess X nd small

end BHPT.SmallCore.DiffuseOwner
