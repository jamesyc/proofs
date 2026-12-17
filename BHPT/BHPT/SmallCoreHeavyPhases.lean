module
public import BHPT.SmallCoreHeavySource

@[expose] public section

/-! Actual sample-first chronology. A single two-stage stream covers
each nonseed site exactly once. This includes zero-weight bad sites. -/
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}

noncomputable def Source.goodMass (A : Source F T R) (i : Fin b)
    (L : List (Fin (F i).order)) : Rat :=
  rowMass (L.filter (A.ok i)) (fun u => (tipCount (F i) u:Rat))

def Source.Enough (A : Source F T R) : Prop :=
  ∀ i,(20:Rat)/100*exactMean F ≤ A.goodMass i (A.unplaced i)

/-- The sample may be empty if the regular reserve is already supplied
by heavy ranks. Otherwise it uses actual shortest good prefixes. -/
structure Phases (A : Source F T R) where
  front : (i : Fin b)→List (Fin (F i).order)
  back : (i : Fin b)→List (Fin (F i).order)
  split : ∀ i,A.unplaced i=front i++back i
  cap : ∀ i,A.goodMass i (front i)≤(sampleAlpha+2*precision R)*exactMean F

namespace Phases
noncomputable def empty (A : Source F T R) : Phases A :=
  ⟨fun _ => [],A.unplaced,fun _ => rfl,fun _ =>
    Rat.mul_nonneg (Rat.add_nonneg (by decide +kernel)
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt A.p0))) (Rat.le_of_lt A.t0)⟩

theorem exists_open (rich : A.Enough) :
    ∃ P : Phases A,∀ i,sampleAlpha*exactMean F≤A.goodMass i (P.front i) := by
  have pick (i : Fin b) : ∃ U V,A.unplaced i=U++V ∧ sampleAlpha*exactMean F≤A.goodMass i U ∧
      A.goodMass i U≤(sampleAlpha+2*precision R)*exactMean F := by
    have lo := Rat.mul_le_mul_of_nonneg_right (show sampleAlpha≤(20:Rat)/100 by decide +kernel)
      (Rat.le_of_lt A.t0)
    obtain ⟨U,V,eq,low,high,_⟩ := sample_prefix (F i) (A.root i) (A.seed.live i)
      (exactMean F/(T:Rat)) ((R:Rat)^4) (sampleAlpha*exactMean F) (2*precision R*exactMean F)
      (Rat.mul_pos (by decide +kernel) A.t0)
      (Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos (by decide) A.p0) A.t0))
      (Rat.le_trans lo (rich i)) (A.small_site i)
    exact ⟨U,V,eq,low,by rw [Rat.add_mul]; exact Rat.le_of_lt high⟩
  let L i := Classical.choose (pick i)
  have h := fun i => Classical.choose_spec (Classical.choose_spec (pick i))
  exact ⟨⟨L,fun i => Classical.choose (Classical.choose_spec (pick i)),
    fun i => (h i).1,fun i => (h i).2.2⟩,fun i => (h i).2.1⟩

variable (P : Phases A)

noncomputable def part (sample : Bool) (i : Fin b) := if sample then P.front i else P.back i

noncomputable def stream (sample : Bool) : List (Task F 1 4) :=
  (List.finRange b).flatMap fun i => (P.part sample i).map (A.task sample i)

noncomputable def all : List (Task F 1 4) := P.stream true ++ P.stream false

theorem stream_iff (tag : Bool) (s : Task F 1 4) :
    s∈P.stream tag↔∃ i u,u∈P.part tag i ∧ s=A.task tag i u := by
  simp only [stream,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  simp only [eq_comm]

theorem part_sub (tag : Bool) (i : Fin b) : (P.part tag i).Sublist (A.unplaced i) := by
  rw [P.split i]
  cases tag
  · exact List.sublist_append_right _ _
  · exact List.sublist_append_left _ _

theorem genuine (s : Task F 1 4) (sm : s∈P.all) :
    ∃ tag i u,u∈A.unplaced i ∧ s=A.task tag i u := by
  rcases List.mem_append.mp sm with h|h
  · obtain ⟨i,u,m,e⟩ := (P.stream_iff true s).mp h
    exact ⟨true,i,u,(P.part_sub true i).subset m,e⟩
  · obtain ⟨i,u,m,e⟩ := (P.stream_iff false s).mp h
    exact ⟨false,i,u,(P.part_sub false i).subset m,e⟩

theorem full (i : Fin b) (u : Fin (F i).order) (m : u∈A.unplaced i) :
    ∃ tag,A.task tag i u∈P.all := by
  rw [P.split i] at m
  rcases List.mem_append.mp m with h|h
  · exact ⟨true,List.mem_append_left _ ((P.stream_iff _ _).mpr ⟨i,u,h,rfl⟩)⟩
  · exact ⟨false,List.mem_append_right _ ((P.stream_iff _ _).mpr ⟨i,u,h,rfl⟩)⟩

def Before (A : Source F T R) (s k : Task F 1 4) : Prop :=
  ∀ eq : s.read.guest=k.read.guest, (eq ▸ s.original)≠k.original ∧
    (F k.read.guest).graph.depth (A.root k.read.guest) (eq ▸ s.original)≤
      (F k.read.guest).graph.depth (A.root k.read.guest) k.original

theorem stream_chron (tag : Bool) : (P.stream tag).Pairwise (Before A) := by
  unfold stream
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    have ord := (order_parent_first (F i) (A.root i) (A.seed.live i)).sublist (P.part_sub tag i)
    have nd := (P.part_sub tag i).nodup (order_distinct _ _ _)
    apply List.Pairwise.map (A.task tag i) _ (List.Pairwise.and nd ord)
    intro u v both e
    have h : e=rfl := Subsingleton.elim _ _
    cases h
    exact both
  · apply (List.nodup_finRange b).imp
    intro i j ne s sm t tm eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp sm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp tm
    exact False.elim (ne eq)

theorem chronological : P.all.Pairwise (Before A) := by
  refine List.pairwise_append.mpr ⟨P.stream_chron _,P.stream_chron _,?_⟩
  intro s sm k km eq
  obtain ⟨i,u,um,rfl⟩ := (P.stream_iff _ _).mp sm
  obtain ⟨j,v,vm,rfl⟩ := (P.stream_iff _ _).mp km
  change i=j at eq
  subst j
  have ord := order_parent_first (F i) (A.root i) (A.seed.live i)
  have nd := order_distinct (F i) (A.root i) (A.seed.live i)
  change (A.unplaced i).Nodup at nd
  rw [P.split i] at nd
  rw [show order (F i) (A.root i) (A.seed.live i)=P.front i++P.back i from P.split i] at ord
  exact ⟨(List.nodup_append.mp nd).2.2 u um v vm,(List.pairwise_append.mp ord).2.2 u um v vm⟩

theorem before_task {L K : List (Task F 1 4)} {s : Task F 1 4}
    (cut : P.all=L++s::K) (a : Task F 1 4) (m : a∈L) : Before A a s := by
  have h := P.chronological
  rw [cut] at h
  exact (List.pairwise_append.mp h).2.2 a m _ List.mem_cons_self

theorem fresh {L K : List (Task F 1 4)} {s : Task F 1 4} {X : Ledger F 4} {xs : List (Fin b)}
    (cut : P.all=L++s::K) (tr : Trace A.layout .directed A.start L xs X) :
    s.original∉X.block.live s.read.guest := by
  intro used
  have inall : s∈P.all := cut ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨tag,i,u,um,rfl⟩ := P.genuine _ inall
  obtain ⟨a,am,e,paid⟩ := tr.new_original_has_task i u used (A.off _ _ um).2
  exact (P.before_task cut a am e).1 paid

end Phases
end BHPT.SmallCore.Heavy
