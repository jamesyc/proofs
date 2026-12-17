module
public import BHPT.SmallCoreDiffuseSampleStock
public import BHPT.SmallCoreBlockPressureReady

@[expose] public section

/-! Real opening eligibility and a running original-core invariant for
the diffuse sample. Seed effects are explicit; later neighbor-load
concentration is not presumed. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs

def State.LiveCore {F : Family b} (S : State F) : Prop :=
  ∀ i u,u∈S.live i→u∈(F i).coreLabels

theorem State.StepRecord.live_core {F : Family b} {S : State F} {i : Fin b}
    {u : Fin (F i).order} {a : Fin b} (R : S.StepRecord i u a)
    (was : S.LiveCore) (site : u∈(F i).coreLabels) : R.next.LiveCore := by
  intro j z appears
  by_cases same : j=i
  · subst j
    have h : z∈u::S.live i := R.liveHere ▸ appears
    rcases List.mem_cons.mp h with eq | prior
    · subst z; exact site
    · exact was i z prior
  · exact was j z (R.liveAway j same ▸ appears)

theorem State.occupied_core_count {F : Family b} {S : State F} (H : S.LiveCore) (i : Fin b) :
    (S.occupied i).length≤(F i).coreCount := by
  unfold State.occupied
  rw [List.length_map]
  exact (S.distinct i).length_le_of_subset (H i)

namespace Chronology.Trace
variable {F : Family b} {p r : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {S E : Ledger F r} {L : List (Task F p r)} {tr : List (Fin b)}

theorem live_core (run : Trace P mode S L tr E) (init : S.block.LiveCore)
    (core : ∀ step∈L,step.original∈(F step.read.guest).coreLabels) :
    E.block.LiveCore := by
  induction run with
  | done => exact init
  | step curr step tail ok a _ _ _ ih =>
    exact ih ((one P mode curr step ok a).recorded.live_core init (core step List.mem_cons_self))
      (fun e em => core e (List.mem_cons_of_mem _ em))

theorem new_original_has_task (run : Trace P mode S L tr E)
    (i : Fin b) (u : Fin (F i).order) (now : u∈E.block.live i) (notSeed : u∉S.block.live i) :
    ∃ step∈L,∃ eq : step.read.guest=i, eq ▸ step.original=u := by
  induction run with
  | done => exact False.elim (notSeed now)
  | step curr step tail ok a _ _ run ih =>
    let R := (one P mode curr step ok a).recorded
    by_cases h : u∈R.next.live i
    · by_cases eq : step.read.guest=i
      · subst i
        have together : u∈step.original::curr.block.live step.read.guest := R.liveHere ▸ h
        exact ⟨step,List.mem_cons_self,rfl,((List.mem_cons.mp together).resolve_right notSeed).symm⟩
      · exact False.elim (notSeed ((R.liveAway i (fun same => eq same.symm)) ▸ h))
    · obtain ⟨k,km,eq,w⟩ := ih now h
      exact ⟨k,List.mem_cons_of_mem _ km,eq,w⟩

/-- An earlier running trace contributes at most one neighbor besides the
preassigned drivers: any nonseed earlier neighbor must be the unique
parent in the original rooted tree, irrespective of sampled host. -/
theorem predecessor_cap_from_trace (run : Trace P mode S L tr E)
    (i : Fin b) (root u : Fin (F i).order)
    (earlier : ∀ step∈L,∀ eq : step.read.guest=i,
      (F i).graph.depth root (eq ▸ step.original)≤(F i).graph.depth root u) :
    (E.block.predecessorNames i u).length≤(S.block.live i).length+1 := by
  let fixed := S.block.live i
  let rest := (E.block.live i).filter (fun x => decide (x∉fixed))
  have seedKept : fixed⊆E.block.live i := fun x xm => (run.keeps_original i x xm).1
  have split : (E.block.live i).Perm (fixed++rest) := by
    apply (List.perm_ext_iff_of_nodup (E.block.distinct i) ?_).mpr
    · intro u
      simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,rest]
      exact ⟨fun has => if h : u∈fixed then .inl h else .inr ⟨has,h⟩,
        fun h => h.elim (fun z => seedKept z) And.left⟩
    · exact List.nodup_append.mpr ⟨S.block.distinct i,(E.block.distinct i).filter _,
        fun a am x xm eq => of_decide_eq_true (List.mem_filter.mp xm).2 (eq ▸ am)⟩
  apply E.block.predecessor_cap_from_root_order i root u fixed rest split
  intro v vm
  obtain ⟨e,notSeed⟩ := List.mem_filter.mp vm
  obtain ⟨step,hm,eq,val⟩ := run.new_original_has_task i v e (of_decide_eq_true notSeed)
  exact val ▸ earlier step hm eq

end Chronology.Trace
end BHPT.SmallCore.BlockEligibility

namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility Chronology LoadCaps PaperPressure
variable {F : Family b} {t ρ : Rat}

theorem Prepared.initial_offer (P : Prepared F t ρ) (i : Fin b) (u : Fin (F i).order)
    (base : List (Fin b)) (nd : base.Nodup) :
    base.length ≤ (P.initial.offered i u (.owners P.owners) base []).length+32002000 := by
  have occupancy : ∀ j,(P.initial.occupied j).length≤2000 := by
    intro j
    simpa only [State.occupied,List.length_map] using P.seed_count j
  have protection := P.initial.owners_ban_length i P.owners 2000 2000 8 occupancy
    (P.labels.owned_capacity P.design i) (fun x => (Nat.le_of_eq (P.labels.roster_count P.design x)))
  have pre : (P.initial.predecessorNames i u).length≤2000 := by
    unfold State.predecessorNames
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (P.seed_count i)
  have noEdges : ∀ y,(P.initial.usedNeighbors y).length≤0 := by
    intro y
    exact Nat.le_trans (P.initial.used_neighbors_degree_bound y) (by
      unfold Graph.degree
      rw [P.safe_start.2.2.2]
      simp)
  have h := P.initial.side_budget i u (.owners P.owners) base [] nd 2000 0 (2000*8*2000) 2000 0
    (occupancy i) protection pre (fun y _ => noEdges y) (by simp)
  have cap : (2000:Nat)+2000*8*2000=32002000 := by decide +kernel
  simpa only [Nat.zero_mul,Nat.add_zero,Nat.add_assoc,cap] using h

/-- At the real first draw, the original owner reservations do not
spend the sample margin, on the same mask that will be read afterwards. -/
theorem Prepared.first_ready (P : Prepared F t ρ) {r p : Nat}
    (Q : SampleFactorial.PoolLayout b p) (step : Task F p r)
    (fresh : step.original∉P.initial.live step.read.guest)
    (big : ownerCutoff≤b)
    (sized : b≤22*Q.poolSize step.read.pool)
    (minDen : Q.minDenom step.read.pool =
      sampleDenom ((1:Rat)/1000) (Q.poolSize step.read.pool))
    (mask : (199:Rat)/200*((1:Rat)/1000)*(Q.poolSize step.read.pool:Rat)≤((step.base Q).length:Rat)) :
    ready Q (.owners P.owners) (⟨P.initial,fun _ _ => 0⟩ : Ledger F r) step := by
  refine ⟨fresh,?_⟩
  let q := Q.poolSize step.read.pool
  have empty : guard (fun _ _ => 0 : Bank r b) step.active step.cap = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨j,_,falseCap⟩ := (guard_iff _ _ _ _).mp ha
    exact Nat.not_lt_zero _ falseCap
  have h := P.initial_offer step.read.guest step.original (step.base Q) (step.base_nodup Q)
  unfold options
  change Q.minDenom step.read.pool≤
    (P.initial.offered step.read.guest step.original (.owners P.owners) (step.base Q)
      (guard (fun _ _ => 0) step.active step.cap)).length
  rw [empty,minDen]
  apply sample_denom_fits
  have qN : 6400400000000≤q := by unfold ownerCutoff at big; omega
  have qR := Rat.natCast_le_natCast.mpr qN
  have offerR := Rat.natCast_le_natCast.mpr h
  push_cast at offerR
  change (199:Rat)/200*((1:Rat)/1000)*(q:Rat)≤_ at mask
  change (99:Rat)/100*((1:Rat)/1000)*(q:Rat)≤_
  grind

end BHPT.SmallCore.DiffuseOwner
