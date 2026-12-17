module
public import BHPT.SmallCoreExceptionalCyclicSources
public import BHPT.SmallCoreExceptionalSelectedFront

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalCyclic DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {A : Fin (m+1+p)→Tree} {U : List (Fin (m+1+p))} {b K q J : Nat}
    (M : AuxMenu A U n b K q p J)

noncomputable abbrev cyclicSize := (M.labelList .cyclic).length
noncomputable abbrev cyclicAddress (i : Fin (cyclicSize M)) := (M.labelList .cyclic).get i

noncomputable abbrev cyclicLost (E : List (Edge (m+1+p))) :=
  debitForest Z.hostGraph (Z.internalDebits++E)

abbrev cyclicHead (i : Fin p) := i.natAdd (m+1)

theorem cyclicHead_mem (j : Fin p) : cyclicHead (m:=m) j∈Z.exceptionPassive :=
  List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩

/-- The cyclic auxiliary stage uses actual original menu rows, actual
integral ticket counts, the physical passive addresses, and the current
original native history. It exposes each selected-core continuation
with its true earlier installed auxiliary addresses. -/
structure CyclicMenuReceipt (E : List (Edge (m+1+p))) (jp : 0<J) where
  seeds : (i : Fin (cyclicSize M))→SelectedFront (A (cyclicAddress M i)) (m+1+p)
  site : (i : Fin (cyclicSize M))→Fin J→Fin (A (cyclicAddress M i)).order
  listed : ∀ i,(seeds i).fixed=(List.finRange J).map (site i)
  cut : GroupCut (fun i => A (cyclicAddress M i)) (Z.cyclicLost E) Z.hostGraph
    (fun i => (seeds i).fixed) (fun i => (seeds i).seed Z.hostGraph)
    (cyclicAddress M) cyclicHead site jp
  next : List (Edge (m+1+p))
  run : Z.EarlyRun Z.hostGraph Z.internalDebits next
  billing : next.Perm (E++(List.finRange (cyclicSize M)).flatMap (fun i => (cut.guest i).paid))
  lower : ∀ i,10000*U.length≤mass (seeds i).selected (tipCount (A (cyclicAddress M i)))
  upper : ∀ i,mass (seeds i).selected (tipCount (A (cyclicAddress M i)))≤10000*U.length+q
  enoughPaid : J≤cyclicSize M
  placed : ∀ i j,(seeds i).image (site i j)=cyclicAddress M (shift enoughPaid i j)
  source : ∀ i (h : cyclicAddress M i∈U),
    ((seeds i).fixed++(seeds i).selected)⊆(M.original (cyclicAddress M i) h).roster

theorem native_cyclic_menu {E : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (jp : 0<J) (enough : J≤cyclicSize M) (nd : U.Nodup)
    (stock : 10*(J*p+10000*U.length)≤n)
    (outer : U⊆Z.outerLabels)
    (apart : ∀ x∈U,x∉Z.exceptionPassive)
    (fresh : ∀ x∈M.labelList .cyclic,∀ y∈Z.exceptionPassive,
       Orientation.name (x,y)∉(Z.internalDebits++E).map Subtype.val) :
    Nonempty (Z.CyclicMenuReceipt M E jp) := by
  classical
  let label := cyclicAddress M
  let F' := fun i : Fin (cyclicSize M) => A (label i)
  have label_mem (i : Fin (cyclicSize M)) : label i∈M.labelList .cyclic := List.get_mem _ _
  have labelND : (M.labelList .cyclic).Nodup := nd.filter _
  have label_inj : ∀ ⦃a b : Fin (cyclicSize M)⦄,label a=label b→a=b := by
    intro a b eq
    exact Fin.ext (labelND.eq_of_getElem_eq a.isLt b.isLt eq)
  have lift (i : Fin (cyclicSize M)) : label i∈U := ((M.in_group _ .cyclic).mp (label_mem i)).1
  have cutPalette (i : Fin (cyclicSize M)) (j : Fin p) : label i≠cyclicHead (m:=m) j :=
    fun eq => apart _ (lift i) (eq.symm ▸ Z.cyclicHead_mem j)
  have headsInj : ∀ ⦃a b : Fin p⦄,cyclicHead (m:=m) a=cyclicHead (m:=m) b→a=b := by
    intro a b eq
    have h := congrArg (fun y : Fin (m+1+p) => y.val) eq
    change m+1+a.val=m+1+b.val at h
    exact Fin.ext (by omega)
  let original (i : Fin (cyclicSize M)) :=
    M.original (label i) (lift i)
  let data (i : Fin (cyclicSize M)) : CyclicSites (original i) J p U.length :=
    Classical.choice (M.cyclic_with_selected (label_mem i) stock)
  let site := fun i => (data i).sites
  let fixed (i : Fin (cyclicSize M)) := (List.finRange J).map (site i)
  have sourceAux (i : Fin (cyclicSize M)) (j : Fin J) : site i j∈(original i).roster :=
    (data i).source (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  have prepared (i : Fin (cyclicSize M)) :
      ∃ seed : PartialEmbedding (F' i).graph Z.hostGraph (fixed i),
        ∀ j,seed.image (site i j)=label (shift enough i j) := by
    exact seed_cyclic _ _ label label_inj enough i (site i) (data i).auxInjective
      (fun a b => (original i).independent _ (sourceAux i a) _ (sourceAux i b))
  let ini (i : Fin (cyclicSize M)) := Classical.choose (prepared i)
  let front (i : Fin (cyclicSize M)) : SelectedFront (F' i) (m+1+p) := {
    root := site i ⟨0,jp⟩
    fixed := fixed i
    selected := (data i).selected
    each := fun _ h => (original i).core ((data i).source h)
    nd := (data i).distinct
    independent := fun u um v vm =>
      (original i).independent u ((data i).source um) v ((data i).source vm)
    image := (ini i).image
    injectiveOn := fun _ hu _ hv eq => (ini i).injectiveOn hu hv eq
  }
  let cap := (p+(J-1))/J
  have room : p≤J*cap := by
    have d := Nat.mod_add_div (p+(J-1)) J
    change (p+(J-1))%J+J*cap=p+(J-1) at d
    have l := Nat.mod_lt (p+(J-1)) jp
    omega
  have pile (i : Fin (cyclicSize M)) (j : Fin J) :
      cap≤(freeTips (F' i) (front i).fixed (site i j)).length := by
    have supply : p≤J*tipCount (F' i) (site i j) := (data i).capacity j
    have w : cap≤tipCount (F' i) (site i j) := by
      apply Nat.le_of_not_gt
      intro e
      have le := (Nat.le_div_iff_mul_le jp).mp (show tipCount (F' i) (site i j)+1≤cap by omega)
      change (tipCount (F' i) (site i j)+1)*J≤p+(J-1) at le
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm _ J] at le
      omega
    have free : freeTips (F' i) (front i).fixed (site i j)=withheldLeaves (F' i).graph (site i j) := by
      unfold freeTips
      apply List.filter_eq_self.mpr
      intro u h
      simp only [Bool.not_eq_true',decide_eq_false_iff_not]
      intro hu
      obtain ⟨k,_,e⟩ := List.mem_map.mp hu
      change site i k=u at e
      have cu := (original i).core (e ▸ sourceAux i k)
      have d := (withheld_degree _ _ _ h).1
      have big := ((F' i).mem_coreLabels u).mp cu
      omega
    rw [free]
    exact w
  have live (i : Fin (cyclicSize M)) (j : Fin J) : site i j∈(front i).fixed :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have oldImage (i : Fin (cyclicSize M)) (j : Fin J) :
      ((front i).seed Z.hostGraph).image (site i j)=label (shift enough i j) :=
    Classical.choose_spec (prepared i) j
  have unseen (i : Fin (cyclicSize M)) (h : Fin p) :
      cyclicHead (m:=m) h∉(front i).fixed.map ((front i).seed Z.hostGraph).image := by
    intro z
    obtain ⟨u,um,eq⟩ := List.mem_map.mp z
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp um
    rw [oldImage] at eq
    exact cutPalette _ _ eq
  have current (i : Fin (cyclicSize M)) (h : Fin p) :
      (Z.cyclicLost E).Adj (label (shift enough i (phase jp h))) (cyclicHead h) :=
    debit_adj_of_fresh_name (Z.internalDebits++E) (cutPalette _ _)
      (fresh _ (label_mem _) _ (Z.cyclicHead_mem h))
  obtain ⟨cut⟩ := pay_cyclic_group F' (Z.cyclicLost E) Z.hostGraph (fun i => (front i).fixed)
    (fun i => (front i).seed Z.hostGraph) label cyclicHead label_inj headsInj cutPalette site
    (fun i => (data i).auxInjective) enough jp cap room pile live oldImage unseen current
    (fun _ h => (mem_debitForest.mp h).1)
  have oldOuter (i : Fin (cyclicSize M)) (u : Fin (F' i).order) (h : u∈(front i).fixed) :
      ((front i).seed Z.hostGraph).image u∈Z.outerLabels := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [oldImage]
    exact outer (lift _)
  have headOuter (h : Fin p) : cyclicHead (m:=m) h∈Z.outerLabels :=
    List.mem_append_left _ (List.mem_append_right _ (Z.cyclicHead_mem h))
  obtain ⟨next,⟨native⟩,bill⟩ := run.pay_actual_cyclic Z cut live oldOuter headOuter (fun _ h => h)
  exact ⟨⟨front,site,fun _ => rfl,cut,next,native,bill,fun i => (data i).selectedLower,
    fun i => (data i).selectedUpper,enough,oldImage,fun i _ => (data i).source⟩⟩

end BHPT.SmallCore.Regular.Layout
