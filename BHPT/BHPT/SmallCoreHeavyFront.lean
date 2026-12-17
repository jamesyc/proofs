module
public import BHPT.SmallCoreHeavyReady

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}

namespace Phases
variable (P : Phases A)

def FrontOK (S : Ledger F 4) (L : List (Task F 1 4)) : Prop :=
  ∃ K xs,P.stream true=K++L ∧ Trace A.layout .directed A.start K xs S ∧ A.Caps S.usage ∧
    ∀ x,(S.usage 3 x:Rat)≤(11:Rat)/1000*exactMean F

theorem front_initial : P.FrontOK A.start (P.stream true) :=
  ⟨[],[],rfl,.done _,A.start_caps,fun _ => by
    change ((0:Nat):Rat)≤_
    have t:=A.t0
    push_cast
    grind⟩

theorem front_ready (S : Ledger F 4) (s : Task F 1 4) (L : List (Task F 1 4))
    (live : P.FrontOK S (s::L)) : ready A.layout .directed S s := by
  obtain ⟨K,xs,eq,tr,caps,cost⟩ := live
  have sm : s∈P.stream true := by rw [eq];exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨i,u,um,rfl⟩ := (P.stream_iff true _).mp sm
  apply P.next_ready (K:=L++P.stream false) true i u _ _ tr caps
  · intro x
    have hx := cost x
    have t:=A.t0
    grind
  · simp only [all,eq,List.append_assoc,List.cons_append]
  · intro _
    rw [eq]
    exact List.subset_append_left _ _

theorem front_preserve (S : Ledger F 4) (s : Task F 1 4) (L : List (Task F 1 4))
    (ok : ready A.layout .directed S s)
    (a : {x // x∈options A.layout .directed S s}) (live : P.FrontOK S (s::L)) :
    P.FrontOK (Chronology.next A.layout .directed S s ok a) L := by
  obtain ⟨K,xs,eq,tr,caps,cost⟩ := live
  have sm : s∈P.stream true := by rw [eq];exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨i,u,um,rfl⟩ := (P.stream_iff true _).mp sm
  have un := (P.part_sub true i).subset um
  have add := A.can_add _ a.property
  refine ⟨K++[A.task true i u],xs++[a.val],by simp [eq],
    history_join tr (.step S _ [] ok a [] _ (.done _)),
    A.caps_update _ caps true i u un _ add,A.sample_update i u un _ cost _ add⟩

end Phases
end BHPT.SmallCore.Heavy
