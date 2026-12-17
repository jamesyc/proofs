module
public import BHPT.SmallCoreHeavyMissed

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}
open RegularGreedy

theorem trace_directed {L : List (Task F 1 4)} {xs : List (Fin b)} {S E : Ledger F 4}
    (tr : Trace A.layout .directed S L xs E) (old : S.block.Nonreciprocal) :
    E.block.Nonreciprocal := by
  induction tr with
  | done => exact old
  | step S s L ok a xs E tail ih =>
    apply ih
    exact (one A.layout .directed S s ok a).recorded.directed_choice_kept old
      (s.base A.layout) (LoadCaps.guard S.usage s.active s.cap) a.property

namespace Phases
variable (P : Phases A)

theorem full_core {xs : List (Fin b)} {E : Ledger F 4}
    (tr : Trace A.layout .directed A.start P.all xs E) :
    FullCore E.block := by
  have live := tr.live_core A.fixed (fun s sm => (P.original s sm).1)
  refine ⟨A.size,fun i => ?_⟩
  apply (List.perm_ext_iff_of_nodup (E.block.distinct i) ((List.nodup_finRange _).filter _)).mpr
  intro u
  refine ⟨live i u,fun m => ?_⟩
  by_cases seed : u∈A.seed.live i
  · exact (tr.keeps_original i u seed).1
  obtain ⟨tag,job⟩ := P.full i u ((order_iff _ _ _ _).mpr ⟨m,seed⟩)
  exact run_task_live tr _ job

theorem good_total {xs : List (Fin b)} {E : Ledger F 4}
    (tr : Trace A.layout .directed A.start P.all xs E) (rich : A.Enough) :
    (20:Rat)/100*exactMean F*(b:Rat)≤(mass (List.finRange b) (E.usage 3):Rat) := by
  have lower := rowMass_le (List.finRange b) (fun _ => (20:Rat)/100*exactMean F)
    (fun i => A.goodMass i (A.unplaced i)) (fun i _ => rich i)
  rw [rowMass_const,List.length_finRange,←P.all_good_mass,rowMass_nat] at lower
  change _≤(total E.usage 3:Rat)
  rwa [total_eq tr]

theorem stable {S : Ledger F 4} {xs : List (Fin b)}
    (first : Trace A.layout .directed A.start (P.stream true) xs S)
    (H : P.Finished S (P.stream false)) (even : b=2*(b/2))
    (cost : ∀ x,(S.usage 3 x:Rat)≤(11:Rat)/1000*exactMean F)
    (regime : (∀ x,S.usage 3 x=0) ∨ A.Enough) :
    ∀ x y,(H.dest.usage 3 x:Rat)≤(H.dest.usage 3 y:Rat)+10*precision R*exactMean F := by
  rw [←H.book]
  apply one_pool_wide_gap H.legal (by have n:=A.wide;omega) even _ _ A.p0 A.tiny_limit
    (Rat.le_of_lt A.t0) cost _ _ _ _ (P.missed first H)
  · rcases regime with z | rich
    · exact .inl z
    right
    rw [←total_final,H.book]
    exact P.good_total (P.full_log first H) rich
  · intro m mm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp mm
    exact e.small P (List.mem_append_right _ (P.log_mem H e em))
  · intro m mm
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mm
    exact e.half
  · intro m mm
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mm
    exact e.nd
end Phases

/-- Common output for both concentrated regimes, retaining the actual
sample trajectory and subsequent bookings in the same four counters. -/
structure Delivery (A : Source F T R) (sample : Bool) where
  plan : Phases A
  mid : Ledger F 4
  hosts : List (Fin b)
  front : Trace A.layout .directed A.start (plan.stream true) hosts mid
  back : plan.Finished mid (plan.stream false)
  spread : ∀ x y,(back.dest.usage 3 x:Rat)≤(back.dest.usage 3 y:Rat)+10*precision R*exactMean F
  expands : sample=true→plan.Expanded hosts

theorem Source.deliver (A : Source F T R) (even : b=2*(b/2)) (sample : Bool)
    (eligible : sample=true→A.Enough) : Nonempty (Delivery A sample) := by
  cases sample with
  | true =>
    have rich := eligible rfl
    obtain ⟨P,lower⟩ := Phases.exists_open rich
    obtain ⟨xs,X,tr,caps,cost,exp⟩ := P.expanding_front lower
    obtain ⟨H⟩ := P.finish tr caps cost
    exact ⟨⟨P,X,xs,tr,H,P.stable tr H even cost (.inr rich),fun _ => exp⟩⟩
  | false =>
    let P := Phases.empty A
    have tr : Trace A.layout .directed A.start (P.stream true) [] A.start := by
      have e : P.stream true=[] := by simp [P,Phases.stream,Phases.part,Phases.empty]
      rw [e];exact .done _
    have cost (x : Fin b) : (A.start.usage 3 x:Rat)≤(11:Rat)/1000*exactMean F := by
      change ((0:Nat):Rat)≤_
      have t := A.t0
      push_cast
      grind
    obtain ⟨H⟩ := P.finish tr A.start_caps cost
    exact ⟨⟨P,A.start,[],tr,H,P.stable tr H even cost (.inl (fun _ => rfl)),by simp⟩⟩
end BHPT.SmallCore.Heavy
