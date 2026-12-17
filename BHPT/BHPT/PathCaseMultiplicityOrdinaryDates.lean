module
public import BHPT.PathCaseMultiplicityCalibrated
public import BHPT.PathCaseMultiplicityDateUnion

@[expose] public section

namespace BHPT.PathCase.CalibratedHistorySpec
open Coins Nibble
variable {v m : Nat} {G : Hypergraph v m} {ι : Type}
variable {J B N K : Nat} {Rows : List (TrackedRow v m)} {L : List ι}
    {T : ι→ProductTest v m} {U : ι→List (Fin v)} {s lam r u t rb tb : Rat}
variable (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)

structure DemandBook (C : CalibratedHistorySpec G J B N K Rows L T U s lam r u t rb tb)
    (k : Nat) (q : Rat) where
  coordinates : Fin k→List (Fin m)
  disjoint : ∀ i j,i≠j → ∀ e∈coordinates j,e∉coordinates i
  load : ∀ i H a,((coordinates a).map (fun e=>C.p i H (.inl e))).sum≤q

noncomputable def dated {k : Nat} {q : Rat} (D : DemandBook C k q)
    (times : List (Fin J)) (len : times.length=k) (day : Fin J) : ScheduledProposal G q where
  law := C.p day
  legal := C.legal day
  covers := (datePlaces times len day).map D.coordinates
  disjoint := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange k).filter _).imp
    exact fun {i j} ne=>D.disjoint i j ne
  cap := by
    intro h A yes
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp yes
    exact D.load day h a
  good := C.admissible day

noncomputable def datedSteps {k : Nat} {q : Rat} (q0 : 0≤q) (D : DemandBook C k q)
    (times : List (Fin J)) (len : times.length=k) :
    List (BoundedStep (History G)) :=
  ((List.finRange J).map (C.dated D times len)).map (ScheduledProposal.kernel q0)

theorem dated_same_trial {k : Nat} {q : Rat} (q0 : 0≤q) (D : DemandBook C k q)
    (times : List (Fin J)) (len : times.length=k) :
    (C.datedSteps q0 D times len).map BoundedStep.trial=C.steps.map BoundedStep.trial := by
  unfold datedSteps steps
  simp only [List.map_map]
  rfl

theorem dated_mass {k : Nat} {q : Rat} (q0 : 0≤q) (D : DemandBook C k q)
    (times : List (Fin J)) (len : times.length=k) (H : History G) :
    survivingMass (C.datedSteps q0 D times len) H≤q^k := by
  have a := ScheduledProposal.scheduled_joint_acceptance q0
    ((List.finRange J).map (C.dated D times len)) H
  unfold datedSteps
  simp only [List.map_map] at a
  have f : (fun j=>(C.dated D times len j).covers.length)=(fun j=>(datePlaces times len j).length) :=
    funext (fun j=>List.length_map _)
  simp only [Function.comp_def] at a
  rw [f,date_places_sum] at a
  simpa only [List.map_map,Function.comp_def] using a

end BHPT.PathCase.CalibratedHistorySpec
