module
public import BHPT.SmallCoreDiffuseEligibility

@[expose] public section

/-! The used simple-graph degree is charged to the full original core
degree of live vertices at that same host, on every native trace. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs

namespace State
variable {F : Family b} (S : State F)

def Charged : Prop :=
  ∀ e∈S.used.edges,∃ o : Leaf.Occurrence F,
    o∈Leaf.occurrences F ∧ S.IsInternal o ∧ S.hostName o=e.val

private theorem sorted_host_name (e : Edge b) : Orientation.name (e.low,e.high)=e.val := by
  unfold Orientation.name
  have h : e.low.val≤e.high.val := Nat.le_of_lt e.property
  rw [ite_eq_left h]
  rfl

theorem StepRecord.charged {i : Fin b} {u : Fin (F i).order} {a : Fin b}
    (R : S.StepRecord i u a) (old : S.Charged) : R.next.Charged := by
  intro e used
  rw [R.usedExact] at used
  rcases List.mem_append.mp used with before | new
  · obtain ⟨o,occ,h,name⟩ := old e before
    exact ⟨o,occ,⟨(R.keepsOriginal _ _ h.1).1,(R.keepsOriginal _ _ h.2).1⟩,
      (R.old_names_same o h).trans name⟩
  · obtain ⟨y,ym,name⟩ :
        ∃ y∈S.predecessorNames i u,Orientation.name (a,y)=e.val := by
      rcases new_edge_spec.mp new with lo | hi
      · exact ⟨e.high,lo.2,by rw [←lo.1]; exact sorted_host_name e⟩
      · exact ⟨e.low,hi.2,by rw [←hi.1]; exact (Orientation.name_swap (e.low,e.high)).trans (sorted_host_name e)⟩
    obtain ⟨w,wm,rel,wy⟩ := (S.predecessor_names_iff i u y).mp ym
    obtain ⟨f,fm,ends⟩ := rel
    have hu : u∈R.next.live i := R.liveHere ▸ List.mem_cons_self
    have hw := (R.keepsOriginal i w wm).1
    have write : (R.next.placement i).image w=y := (R.oldImages i w wm).trans wy
    let o : Leaf.Occurrence F := ⟨i,f⟩
    refine ⟨o,Leaf.occurs_iff.mpr fm,?_⟩
    rcases ends with ⟨lo,hi⟩ | ⟨hi,lo⟩
    · refine ⟨⟨lo ▸ hu,hi ▸ hw⟩,?_⟩
      change Orientation.name ((R.next.placement i).image f.low,(R.next.placement i).image f.high)=e.val
      rwa [←lo,←hi,R.newImage,write]
    · refine ⟨⟨lo ▸ hw,hi ▸ hu⟩,?_⟩
      change Orientation.name ((R.next.placement i).image f.low,(R.next.placement i).image f.high)=e.val
      rw [←lo,←hi,R.newImage,write]
      exact (Orientation.name_swap (a,y)).trans name

noncomputable def liveAt (x : Fin b) (i : Fin b) : List (Fin (F i).order) :=
  (S.live i).filter (fun u => decide ((S.placement i).image u=x))

noncomputable def coreDegreeLoad (x : Fin b) : Nat :=
  mass (List.finRange b) (fun i => mass (S.liveAt x i) (F i).coreGraph.degree)

private noncomputable def chargeNames (x : Fin b) : List (Orientation.Arc b) :=
  (List.finRange b).flatMap fun i => (S.liveAt x i).flatMap fun u =>
    (((F i).coreGraph.edges.filter (fun f => decide (u=f.low ∨ u=f.high))).map
      (fun f => S.hostName (⟨i,f⟩ : Leaf.Occurrence F)))

theorem used_degree_from_live (charged : S.Charged) (core : S.LiveCore) (x : Fin b) :
    S.used.degree x≤S.coreDegreeLoad x := by
  let A := (S.used.edges.filter fun e => decide (x=e.low ∨ x=e.high)).map Subtype.val
  have an : A.Nodup := List.Pairwise.map Subtype.val (fun _ _ ne eq => ne (Subtype.ext eq)) (S.used.nodup.filter _)
  have sub : A⊆S.chargeNames x := by
    intro m mm
    have hm : m∈(S.used.edges.filter (fun e => decide (x=e.low ∨ x=e.high))).map (fun (e : Edge b) => e.val) := mm
    obtain ⟨e,he,name⟩ := List.mem_map.mp hm
    rw [←name]
    obtain ⟨eused,einc⟩ := List.mem_filter.mp he
    obtain ⟨o,occ,internal,hn⟩ := charged e eused
    have eName : Orientation.name (e.low,e.high)=e.val := sorted_host_name e
    have ends := Leaf.sorted_name_inj (hn.trans eName.symm)
    have touched : (S.placement o.1).image o.2.low=x ∨ (S.placement o.1).image o.2.high=x := by
      have hor := of_decide_eq_true einc
      rcases ends with ⟨l,h⟩ | ⟨l,h⟩ <;> rcases hor with e | e
      · exact .inl (l.trans e.symm)
      · exact .inr (h.trans e.symm)
      · exact .inr (h.trans e.symm)
      · exact .inl (l.trans e.symm)
    have og : o.2∈(F o.1).coreGraph.edges := by
      apply ((F o.1).graph.mem_induce (F o.1).coreLabels o.2).mpr
      exact ⟨Leaf.occurs_iff.mp occ,core _ _ internal.1,core _ _ internal.2⟩
    have bill (u : Fin (F o.1).order) (live : u∈S.live o.1)
        (atX : (S.placement o.1).image u=x) (inc : u=o.2.low ∨ u=o.2.high) :
        e.val∈S.chargeNames x := by
      apply List.mem_flatMap.mpr
      refine ⟨o.1,List.mem_finRange _,List.mem_flatMap.mpr ⟨u,?_,?_⟩⟩
      · exact List.mem_filter.mpr ⟨live,decide_eq_true atX⟩
      · exact List.mem_map.mpr ⟨o.2,List.mem_filter.mpr ⟨og,decide_eq_true inc⟩,hn⟩
    exact touched.elim (fun h => bill _ internal.1 h (.inl rfl))
      (fun h => bill _ internal.2 h (.inr rfl))
  have n := an.length_le_of_subset sub
  change A.length≤_ at n
  have billSize : (S.chargeNames x).length=S.coreDegreeLoad x := by
    unfold chargeNames coreDegreeLoad mass
    rw [List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [List.length_flatMap]
    simp only [List.length_map]
    rfl
  rw [billSize] at n
  unfold Graph.degree
  simpa only [A,List.length_map] using n

theorem StepRecord.load_update {i : Fin b} {u : Fin (F i).order} {a : Fin b}
    (R : S.StepRecord i u a) (x : Fin b) :
    R.next.coreDegreeLoad x=S.coreDegreeLoad x+
      (if x=a then (F i).coreGraph.degree u else 0) := by
  let fee := fun j => mass (S.liveAt x j) (F j).coreGraph.degree
  have localEq (j : Fin b) :
      mass (R.next.liveAt x j) (F j).coreGraph.degree=
        fee j+(if i=j then (if x=a then (F i).coreGraph.degree u else 0) else 0) := by
    have keep (z : Fin (F j).order) (zm : z∈S.live j) :
        decide ((R.next.placement j).image z=x)=decide ((S.placement j).image z=x) := by
      rw [R.oldImages j z zm]
    have tail := List.filter_congr keep
    change mass ((R.next.live j).filter _) _=_
    by_cases eq : i=j
    · subst j
      rw [congrArg (List.filter (fun z => decide ((R.next.placement i).image z=x))) R.liveHere,List.filter_cons,tail,R.newImage]
      by_cases h : x=a
      · subst x; simp [fee,liveAt,mass,Nat.add_comm]
      · have ha : a≠x := fun w => h w.symm
        simp [h,ha,fee,liveAt,mass]
    · rw [congrArg (List.filter (fun z => decide ((R.next.placement j).image z=x))) (R.liveAway j (fun back => eq back.symm)),tail]
      simp [eq,fee,liveAt]
  unfold coreDegreeLoad
  have same := congrArg (fun f => mass (List.finRange b) f) (funext localEq)
  rw [same,mass_add]
  have pt := RegularGreedy.indicator_mass [i] (by simp)
    (if x=a then (F i).coreGraph.degree u else 0)
  simp only [List.mem_singleton,List.length_singleton,Nat.mul_one] at pt
  simpa only [eq_comm] using congrArg (fun y => mass (List.finRange b) fee+y) pt

theorem liveAt_single (x : Fin b) (i : Fin b) : (S.liveAt x i).length≤1 := by
  by_cases e : S.liveAt x i=[]
  · simp [e]
  · obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil _ e
    have sub : S.liveAt x i⊆[u] := by
      intro v vm
      have vv := List.mem_filter.mp vm
      have uu := List.mem_filter.mp um
      exact List.mem_singleton.mpr ((S.placement i).injectiveOn vv.1 uu.1
        ((of_decide_eq_true vv.2).trans (of_decide_eq_true uu.2).symm))
    have nd : (S.liveAt x i).Nodup := (S.distinct i).filter _
    exact nd.length_le_of_subset sub

end State

namespace Chronology.Trace
open LoadCaps
variable {F : Family b} {p r : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {S E : Ledger F r} {L : List (Task F p r)} {tr : List (Fin b)}

theorem charged (run : Trace P mode S L tr E) (initial : S.block.Charged) :
    E.block.Charged := by
  induction run with
  | done => exact initial
  | step curr step tail ok a _ _ _ ih =>
    exact ih (State.StepRecord.charged curr.block (one P mode curr step ok a).recorded initial)

theorem degree_charge_row (run : Trace P mode S L tr E) (row : Fin r)
    (weights : ∀ s∈L,(F s.read.guest).coreGraph.degree s.original≤s.increment row)
    (margin : ∀ x,S.block.coreDegreeLoad x≤S.usage row x+D) (x : Fin b) :
    E.block.coreDegreeLoad x≤E.usage row x+D := by
  induction run with
  | done => exact margin x
  | step curr step tail ok a _ _ _ ih =>
    apply ih (fun s hm => weights s (List.mem_cons_of_mem _ hm))
    intro y
    change (one P mode curr step ok a).recorded.next.coreDegreeLoad y≤
      (one P mode curr step ok a).bank row y+D
    rw [(one P mode curr step ok a).recorded.load_update,(one P mode curr step ok a).bankExact]
    unfold updated
    have h := margin y
    have w := weights step List.mem_cons_self
    split <;> omega

end Chronology.Trace
end BHPT.SmallCore.BlockEligibility

namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility Chronology
variable {F : Family b} {t ρ : Rat}

theorem Prepared.initial_degree_load (C : Prepared F t ρ) (x : Fin b) (T : Nat)
    (cap : ∀ i u,u∈(F i).coreLabels→(F i).coreGraph.degree u≤T) :
    C.initial.coreDegreeLoad x≤8*T := by
  have sub (i : Fin b) (u : Fin (F i).order) (live : u∈C.initial.live i)
      (atX : (C.initial.placement i).image u=x) : i∈C.owners x := by
    by_cases H : ∃ o,C.labels.name o=i
    · obtain ⟨o,rfl⟩ := H
      change C.labels.name o∈(row C.design.trace x).map C.labels.name
      apply List.mem_map.mpr
      have occ : x∈(C.labels.initial C.design C.supply).occupied (C.labels.name o) :=
        List.mem_map.mpr ⟨u,live,atX⟩
      exact ⟨o,(C.labels.initial_occupied C.design C.supply o x).mp occ,rfl⟩
    · have diff : i∉C.labels.all := fun h => H ((C.labels.all_iff i).mp h)
      change u∈(C.labels.initial C.design C.supply).live i at live
      rw [C.labels.initial_other C.design C.supply i diff] at live
      contradiction
  have fees (i : Fin b) : mass (C.initial.liveAt x i) (F i).coreGraph.degree ≤
      (if i∈C.owners x then T else 0) := by
    by_cases h : i∈C.owners x
    · rw [ite_eq_left h]
      have le := LoadCaps.mass_monotone (C.initial.liveAt x i) _ (fun _ => T)
        (fun u um => cap i u ((C.initial_core i u (List.mem_filter.mp um).1).1))
      rw [mass_const] at le
      exact Nat.le_trans le (by have s := Nat.mul_le_mul_left T (C.initial.liveAt_single x i)
                                simpa only [Nat.mul_one] using s)
    · have e : C.initial.liveAt x i=[] := List.eq_nil_iff_forall_not_mem.mpr (fun u um =>
        h (sub i u (List.mem_filter.mp um).1 (of_decide_eq_true (List.mem_filter.mp um).2)))
      simp [e,h,mass]
  have h := LoadCaps.mass_monotone (List.finRange b) _ _ (fun i _ => fees i)
  have q := RegularGreedy.indicator_mass (C.owners x) (C.labels.roster_nodup C.design x) T
  change mass (List.finRange b) (fun i => if i∈C.owners x then T else 0)=T*(C.owners x).length at q
  rw [q] at h
  have eight : (C.owners x).length=8 := C.labels.roster_count C.design x
  rw [eight,Nat.mul_comm T] at h
  exact h

/-- At every realized prefix the *actual* used-edge degree is
bounded by its tracked degree-charge row plus the fixed eight-owner
debit. No future-neighbor availability is assumed. -/
theorem Prepared.used_degree_on_trace (C : Prepared F t ρ)
    {p r : Nat} {P : SampleFactorial.PoolLayout b p} {L : List (Task F p r)}
    {E : Ledger F r} {tr : List (Fin b)} (row : Fin r)
    (run : Trace P (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F r) L tr E)
    (site : ∀ s∈L,s.original∈(F s.read.guest).coreLabels)
    (weights : ∀ s∈L,(F s.read.guest).coreGraph.degree s.original≤s.increment row)
    (T : Nat) (seedCap : ∀ i u,u∈(F i).coreLabels→(F i).coreGraph.degree u≤T) (x : Fin b) :
    E.block.used.degree x≤E.usage row x+8*T := by
  have init : C.initial.Charged := by
    intro e hm
    rw [C.safe_start.2.2.2] at hm
    cases hm
  have h := run.degree_charge_row row weights
    (fun y => by simpa only [Nat.zero_add] using C.initial_degree_load y T seedCap) x
  have core := run.live_core (fun i u hu => (C.initial_core i u hu).1) site
  exact Nat.le_trans (E.block.used_degree_from_live (run.charged init) core x) h

end BHPT.SmallCore.DiffuseOwner
