module
public import BHPT.PathCaseASourceFrame

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Decomp Binary Nibble
variable {g K : Nat} {F : Family g} {U : AtomDecomposition F K} (C : U.Trim)

private theorem chamber_site {i : Fin g} {a : Fin C.body.jobs.length} {x : Fin (F i).order}
    (m : x∈C.body.chamber i a) :
    ∃ A,C.body.job a=⟨i,A⟩ ∧ x∈A.free := by
  by_cases b : C.body.here i a
  · obtain ⟨A,e⟩ := C.body.within b
    rw [C.body.chamber_eq e] at m
    exact ⟨A,e,m⟩
  · unfold AtomDecomposition.here at b
    rw [AtomDecomposition.chamber,dite_eq_right b] at m
    cases m

theorem path_seats_distinct (i : Fin g) : (C.body.seats i).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro b m
    obtain ⟨A,e⟩ := C.body.within ((mem_vertices (P:=C.body.here i)).mp m)
    rw [C.body.chamber_eq e]
    exact A.freeDistinct
  apply (nd (C.body.here i)).imp
  intro a b ne x hx y hy same
  subst y
  obtain ⟨A,e,z⟩ := C.chamber_site hx
  obtain ⟨B,f,w⟩ := C.chamber_site hy
  have eq := (C.cuts i).jobs_unique A (C.body.job_assigned e) B (C.body.job_assigned f) _ z w
  subst B
  exact ne (get_inj C.jobs_distinct (e.trans f.symm))

theorem path_seats_not_old {i} {x : Fin (F i).order} (m : x∈C.body.seats i) :
    x∉(U i).anchors := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp m
  obtain ⟨A,e,p⟩ := C.chamber_site h
  exact ((C.cuts i).free_cover x).mp ⟨A,C.body.job_assigned e,p⟩ |>.1

/-- Actual free seats after removing path interiors, not a soundness
claim for the cropped graph as if it were the original tree. -/
theorem path_seat_capacity {v n : Nat} (X : U.Scaffold v)
    (size : ∀ i,(F i).order≤n+1) (i : Fin g) :
    PinMerge.guestPinLoad X.hub i+(C.body.seats i).length≤n+1 := by
  let pins := (U i).hubs.flatMap (U i).pins
  have old : pins.Nodup := by
    have z := (X.valid i).old_nodup (U i)
    change ((U i).skeleton++pins).Nodup at z
    exact (List.nodup_append.mp z).2.1
  have distinct : (pins++C.body.seats i).Nodup := by
    refine List.nodup_append.mpr ⟨old,C.path_seats_distinct i,?_⟩
    intro a ha b hb eq
    subst b
    exact C.path_seats_not_old hb (List.mem_append_left _ (List.mem_append_right _ ha))
  have bound := distinct.length_le_of_subset (l₂:=List.finRange (F i).order) (fun _ _=>List.mem_finRange _)
  rw [List.length_append,List.length_finRange] at bound
  rw [X.quota]
  exact Nat.le_trans bound (size i)

end BHPT.AtomPrep.AtomDecomposition.Trim

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
open Decomp Coins Nibble PinMerge PinColor Binary
variable {v g K n E : Nat} {F : Family g} {U : AtomDecomposition F K}
    {X : U.Scaffold v} {D H : Rat} (v0 : 0<v)
    {J : RosterJointBook X.hub n E D H (rosterLoadProfile X.hub n v0)}
    {G : PColorScale} (B : X.PathSourceBank J G)

theorem path_prepaid_slot_area (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (order : v=2*n+1) (size : ∀ i,(F i).order≤n+1)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D) (D1 : D≤1)
    (limits : ∀ a,(seat.law a).Envelope κ H)
    (pay : 2≤(κ-G.κ)*(v:Rat)) (i : Fin g) (y : Fin v) :
    nativePinMass B.bank (guestSlotPort i y)+seat.demand i y≤1-G.κ/2 := by
  have h := SSeat.paid order κ0 (Rat.le_trans κD D1) (C.path_seat_capacity X size i) pay
  rw [Rat.natCast_add,Rat.mul_add] at h
  exact Rat.le_trans (PinToll.add (J.pin_slot_bound X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass κD D1 i y) (seat.area limits i y)) h

/-- The P paint targets are fixed before the draw by actual old
pin prices and the uncensored working ordinary seat plan. -/
noncomputable def path_targets_from_trim (C : U.Trim) (R : C.body.Expansion) (seat : SeatPlan R v)
    (order : v=2*n+1) (n0 : 0<n) (size : ∀ i,(F i).order≤n+1)
    (D0 : 0<D) (D1 : D≤1) (rem : G.δ≤D)
    (κ : Rat) (κ0 : 0<κ) (κD : κ≤D)
    (limits : ∀ a,(seat.law a).Envelope κ H)
    (pay : 2≤(κ-G.κ)*(v:Rat)) :
    PColorTargets B.bank G :=
  PColorTargets.fromRoster order v0 n0 D0 J X.skeletonEdges X.occupied X.bound.radius B.bank
    B.lines B.mass G rem seat.demand seat.nonneg (B.path_prepaid_slot_area v0 C R seat order size κ κ0 κD D1 limits pay)

end BHPT.AtomPrep.AtomDecomposition.Scaffold.PathSourceBank
