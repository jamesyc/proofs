module
public import BHPT.SmallCoreRegularFringeReplay
public import BHPT.SmallCoreExternalPhysical
public import BHPT.SmallCoreRegularCycleAddresses

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev donorBlock (i : Fin Z.chosen.donors.length) := Z.chosen.donors.get i

theorem donor_mem (i : Fin Z.chosen.donors.length) :
    Z.donorBlock i∈Z.chosen.donors++Z.chosen.regular :=
  List.mem_append_left _ (List.get_mem _ _)

abbrev donorRow (i : Fin Z.chosen.donors.length) := Z.row (Z.donorBlock i) (Z.donor_mem i)

def donorLoc (i : Fin Z.chosen.donors.length) : Edge.Embedding (width n R) (m+1+p) :=
  Z.rowLoc (Z.donorBlock i) (Z.donor_mem i)

abbrev DonorPanel (i : Fin Z.chosen.donors.length) := Panel (Z.donorRow i).paid (m+1+p)

theorem donor_loc_iff {x : Fin (m+1+p)} : x∈Z.donorLabels ↔
    ∃ i : Fin Z.chosen.donors.length,∃ a : Fin (width n R),(Z.donorLoc i).toFun a=x := by
  constructor
  · intro xm
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp xm
    obtain ⟨L,LM,jL⟩ := List.mem_flatten.mp jm
    obtain ⟨i,Li⟩ := List.get_of_mem LM
    obtain ⟨a,atJ⟩ := List.get_of_mem (Li.symm ▸ jL)
    refine ⟨i,Fin.cast (Z.donorRow i).len a,?_⟩
    change activeHost p ((Z.donorBlock i).get (Fin.cast (Z.donorRow i).len.symm
      (Fin.cast (Z.donorRow i).len a)))=activeHost p j
    rw [show Fin.cast (Z.donorRow i).len.symm (Fin.cast (Z.donorRow i).len a)=a from Fin.ext rfl]
    exact congrArg (activeHost p) atJ
  · rintro ⟨i,a,rfl⟩
    exact List.mem_map.mpr ⟨_,List.mem_flatten_of_mem (List.get_mem _ _) (List.get_mem _ _),rfl⟩

/-- Missing real edges inside the fringe, after all known earlier
payments. Each actual edge occurs once. -/
noncomputable def fringeRemainder (E : List (Edge (m+1+p))) : List (Edge (m+1+p)) := by
  classical
  exact (Edge.complete _).filter (fun e => decide
    (e.low∈Z.fringeLabels ∧ e.high∈Z.fringeLabels ∧ e∉E))

theorem mem_fringeRemainder (E : List (Edge (m+1+p))) (e : Edge (m+1+p)) :
    e∈Z.fringeRemainder E ↔ e.low∈Z.fringeLabels ∧ e.high∈Z.fringeLabels ∧ e∉E := by
  classical
  simp [fringeRemainder,Edge.mem_complete]

theorem fringe_remainder_fresh (E : List (Edge (m+1+p))) (nd : E.Nodup) :
    (E++Z.fringeRemainder E).Nodup := by
  classical
  refine List.nodup_append.mpr ⟨nd,(Edge.graphComplete _).nodup.filter _,?_⟩
  intro e em f fm eq
  exact ((Z.mem_fringeRemainder E f).mp fm).2.2 (eq ▸ em)

theorem fringe_remainder_clique (E : List (Edge (m+1+p))) :
    ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
      Orientation.name (x,y)∈(E++Z.fringeRemainder E).map Subtype.val := by
  intro x xm y ym ne
  let e := Edge.ofDistinct x y ne
  have nm : e.val=Orientation.name (x,y) := Leaf.name_ofDistinct ne
  by_cases em : e∈E
  · exact List.mem_map.mpr ⟨e,List.mem_append_left _ em,nm⟩
  · refine List.mem_map.mpr ⟨e,List.mem_append_right _ ((Z.mem_fringeRemainder E e).mpr ?_),nm⟩
    have lo : e.low=x ∨ e.low=y := by unfold e Edge.ofDistinct; split <;> simp [Edge.low]
    have hi : e.high=x ∨ e.high=y := by unfold e Edge.ofDistinct; split <;> simp [Edge.high]
    exact ⟨lo.elim (fun h => h.symm ▸ xm) (fun h => h.symm ▸ ym),
      hi.elim (fun h => h.symm ▸ xm) (fun h => h.symm ▸ ym),em⟩

/-- Each physical fringe remainder edge can be assigned to a native
row. A donor block cannot be asked to pay one of its internal edges:
these were already fully settled by that row. -/
theorem donor_rows_available (E : List (Edge (m+1+p)))
    (inside : ∀ i x y (ne : x≠y),Edge.ofDistinct ((Z.donorLoc i).toFun x) ((Z.donorLoc i).toFun y)
      (fun h => ne ((Z.donorLoc i).injective h))∈E)
    (tail : ∀ e∈Z.fringeRemainder E,e.low∈Z.donorLabels ∨ e.high∈Z.donorLabels) :
    ∀ e∈Z.fringeRemainder E,∃ i : Fin Z.chosen.donors.length,
      ∃ (a : Fin (width n R)) (h : Fin Z.fringeLabels.length),
        (∀ b,Z.fringeLabels.get h≠(Z.donorLoc i).toFun b) ∧
        e.val=Orientation.name ((Z.donorLoc i).toFun a,Z.fringeLabels.get h) := by
  intro e em
  obtain ⟨ef,gf,fresh⟩ := (Z.mem_fringeRemainder E e).mp em
  let verify (i : Fin Z.chosen.donors.length) (a : Fin (width n R)) (head : Fin (m+1+p))
      (hm : head∈Z.fringeLabels) (dist : (Z.donorLoc i).toFun a≠head)
      (eq : e.val=Orientation.name ((Z.donorLoc i).toFun a,head)) :=
    show ∃ (a : Fin (width n R)) (h : Fin Z.fringeLabels.length),
        (∀ b,Z.fringeLabels.get h≠(Z.donorLoc i).toFun b) ∧
        e.val=Orientation.name ((Z.donorLoc i).toFun a,Z.fringeLabels.get h) from by
      obtain ⟨h,hh⟩ := List.get_of_mem hm
      refine ⟨a,h,?_,hh.symm ▸ eq⟩
      intro b m
      have bs : (Z.donorLoc i).toFun b=head := m.symm.trans hh
      have ab : a≠b := fun s => dist ((congrArg (Z.donorLoc i).toFun s).trans bs)
      have edge := inside i a b ab
      apply fresh
      have name : (Edge.ofDistinct ((Z.donorLoc i).toFun a) ((Z.donorLoc i).toFun b)
          (fun h => ab ((Z.donorLoc i).injective h))).val=e.val := by
        rw [Leaf.name_ofDistinct,bs,←eq]
      exact Subtype.ext name ▸ edge
  have sort : Orientation.name (e.low,e.high)=e.val := by
    unfold Orientation.name
    have h : (e.low,e.high).1.val≤(e.low,e.high).2.val := Nat.le_of_lt e.property
    rw [ite_eq_left h]
    rfl
  rcases tail e em with el|eh
  · obtain ⟨i,a,ar⟩ := Z.donor_loc_iff.mp el
    exact ⟨i,verify i a e.high gf (fun h => e.low_ne_high (ar.symm.trans h)) (ar.symm ▸ sort.symm)⟩
  · obtain ⟨i,a,ar⟩ := Z.donor_loc_iff.mp eh
    exact ⟨i,verify i a e.low ef (fun h => e.low_ne_high (h.symm.trans ar)) (by
      rw [ar]
      exact sort.symm.trans (Orientation.name_swap (e.low,e.high)).symm)⟩

end BHPT.SmallCore.Regular.Layout
