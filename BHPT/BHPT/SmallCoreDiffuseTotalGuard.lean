module
public import BHPT.SmallCoreDiffuseGuard

@[expose] public section

/-! Close the sample-weight/degree guard losses for the very next
actual owner-mask menu. Guards are mutually exclusive by task type. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility Chronology LoadCaps PaperPressure

private theorem floor_sample_cap (t : Rat) (t0 : 0≤t) :
    t/100 < (sampleWeightCap t+1:Nat) := by
  let z : Rat := t/100
  have z0 : 0≤z :=
    Rat.mul_nonneg t0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel)))
  have f0 : 0≤z.floor := Rat.le_floor_iff.mpr (by simpa using z0)
  change z < ((z.floor.toNat+1:Nat):Rat)
  rw [Rat.natCast_add,←Rat.intCast_natCast (n := z.floor.toNat),Int.toNat_of_nonneg f0]
  change z < (z.floor:Rat)+(1:Int)
  rw [←Rat.intCast_add]
  exact Rat.lt_floor_add_one z

/-- The global native bills imply the individual, not added, cap loss. -/
theorem sampleTask_guard_bill {F : Family b} {p : Nat} (t : Rat) (t0 : 0<t)
    (T R : Nat) (T0 : 0<T) (B : Bank 3 b)
    (read : SampleFactorial.Site b p) (root u : Fin (F read.guest).order)
    (fixed : List (Fin (F read.guest).order))
    (sampleBill : (total B 1:Rat)≤(b:Rat)*((2:Rat)/10000000000)*t)
    (badBill : total B 2≤2*b*T) :
    let step := sampleTask t T R read root u fixed
    ((guard B step.active step.cap).length:Rat)≤(b:Rat)/5000000 := by
  let good := SiteInventory.good (F read.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u
  have cases : good=true ∨ good=false := by cases good <;> simp
  rcases cases with yes | no
  · change SiteInventory.good (F read.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u=true at yes
    have obs : (guard B (sampleTask t T R read root u fixed).active
        (sampleTask t T R read root u fixed).cap).length ≤ total B 1/(sampleWeightCap t+1) := by
      simpa [sampleTask,yes,LoadCaps.guard] using overload_count B 1 (sampleWeightCap t)
    have h := (Nat.le_div_iff_mul_le (by omega : 0<sampleWeightCap t+1)).mp obs
    have c := Rat.natCast_le_natCast.mpr h
    push_cast at c
    have scale := floor_sample_cap t (Rat.le_of_lt t0)
    push_cast at scale
    have nonneg : 0<=( ((guard B (sampleTask t T R read root u fixed).active
        (sampleTask t T R read root u fixed).cap).length:Nat):Rat) := Rat.natCast_nonneg
    have left := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt scale) nonneg
    have calc1 := Rat.le_trans left (Rat.le_trans c sampleBill)
    dsimp
    apply Rat.le_of_mul_le_mul_right _ t0
    grind
  · change SiteInventory.good (F read.guest) root fixed (t/(T:Rat)) ((R:Rat)^4) u=false at no
    have obs : (guard B (sampleTask t T R read root u fixed).active
        (sampleTask t T R read root u fixed).cap).length ≤ total B 2/(10000000*T+1) := by
      simpa [sampleTask,no,LoadCaps.guard,show (2:Fin 3)≠1 by decide] using overload_count B 2 (10000000*T)
    have h := (Nat.le_div_iff_mul_le (by omega : 0<10000000*T+1)).mp obs
    have c := Rat.natCast_le_natCast.mpr (Nat.le_trans h badBill)
    push_cast at c
    have Tpos : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr T0
    dsimp
    apply Rat.le_of_mul_le_mul_right _ Tpos
    grind

/-- Pay every exclusion in the next actual native sample-prefix
draw from the two total bills. It is enough to control prior sums:
no fresh independence or per-host occupancy bound is required. -/
theorem next_sample_ready {F : Family b} {t ρ : Rat} (C : Prepared F t ρ)
    {p : Nat} {Q : SampleFactorial.PoolLayout b p} {R T : Nat}
    {W : List (Task F p 3)} {xs : List (Fin b)} {E : Ledger F 3}
    (run : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) W xs E)
    (t0 : 0<t) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (actual : ∀ s∈W,∃ (read : SampleFactorial.Site b p)
      (root u : Fin (F read.guest).order),u∈(F read.guest).coreLabels ∧
      s=sampleTask t T R read root u (C.initial.live read.guest))
    (sampleTotal : (mass W (fun s => s.increment 1):Rat)≤(b:Rat)*((2:Rat)/10000000000)*t)
    (badTotal : mass W (fun s => s.increment 2)≤2*b*T)
    (read : SampleFactorial.Site b p) (root u : Fin (F read.guest).order)
    (depth : ∀ s∈W,∀ eq : s.read.guest=read.guest,
      (F read.guest).graph.depth root (eq ▸ s.original)≤(F read.guest).graph.depth root u)
    (fresh : u∉E.block.live read.guest)
    (sized : b≤22*Q.poolSize read.pool)
    (micro : 1000*R^100*T≤Q.poolSize read.pool)
    (denom : Q.minDenom read.pool=sampleDenom ((1:Rat)/1000) (Q.poolSize read.pool))
    (mask : (199:Rat)/200*((1:Rat)/1000)*(Q.poolSize read.pool:Rat)≤
        (((sampleTask t T R read root u (C.initial.live read.guest)).base Q).length:Rat)) :
    ready Q (.owners C.owners) E (sampleTask t T R read root u (C.initial.live read.guest)) := by
  let step := sampleTask t T R read root u (C.initial.live read.guest)
  let q := Q.poolSize read.pool
  have sampleBills : (total E.usage 1:Rat)≤(b:Rat)*((2:Rat)/10000000000)*t := by
    rw [run.total_charge 1]
    simpa [total,mass_const] using sampleTotal
  have badBills : total E.usage 2≤2*b*T := by
    rw [run.total_charge 2]
    simpa [total,mass_const] using badTotal
  have guardBound := sampleTask_guard_bill t t0 T R T0 E.usage read root u
    (C.initial.live read.guest) sampleBills badBills
  have liveCore := run.live_core (fun i w hm => (C.initial_core i w hm).1)
    (fun s hm => by obtain ⟨r,r0,v,core,rfl⟩ := actual s hm; exact core)
  have occ (i : Fin b) : (E.block.occupied i).length≤T :=
    Nat.le_trans (E.block.occupied_core_count liveCore i) (coreCap i)
  have protection := E.block.owners_ban_length read.guest C.owners T 2000 8 occ
    (C.labels.owned_capacity C.design read.guest)
    (fun x => Nat.le_of_eq (C.labels.roster_count C.design x))
  have degree := SampleBank.paper_degree_for_native_tasks C run t0 big T0 ρtiny coreCap tip actual
  have pred := run.predecessor_cap_from_trace read.guest root u depth
  change (E.block.predecessorNames read.guest u).length≤(C.initial.live read.guest).length+1 at pred
  have seed := C.seed_count read.guest
  have pre : (E.block.predecessorNames read.guest u).length≤2001+2*R^2 := by omega
  have D (x : Fin b) : (E.block.usedNeighbors x).length≤K R*T :=
    Nat.le_trans (E.block.used_neighbors_degree_bound x) (degree x)
  let extra := LoadCaps.guard E.usage step.active step.cap
  have dec := E.block.side_budget read.guest u (.owners C.owners)
    (step.base Q) extra (step.base_nodup Q) T extra.length (T*8*2000) (2001+2*R^2) (K R*T)
    (occ read.guest) protection pre (fun x _ => D x) (Nat.le_refl _)
  have balance : T+T*8*2000+K R*T*(2001+2*R^2)≤PaperPressure.side R T := by
    unfold PaperPressure.side
    have eq : T*8*2000=16000*T := by
      rw [Nat.mul_assoc,Nat.mul_comm T]
    rw [eq,Nat.mul_comm (K R*T)]
    omega
  have old := Nat.le_trans balance (side_scale R T q big micro)
  have total : (step.base Q).length≤(options Q (.owners C.owners) E step).length+
      q/(1000*R^40)+extra.length := by
    change (step.base Q).length≤(options Q (.owners C.owners) E step).length+
      T+T*8*2000+K R*T*(2001+2*R^2)+extra.length at dec
    omega
  have totalRat := Rat.natCast_le_natCast.mpr total
  push_cast at totalRat
  have q0 : 0≤(q:Rat) := Rat.natCast_nonneg
  have DN : 100000000≤1000*R^40 := by
    have h := Nat.pow_le_pow_left big 40
    have bad : 100000000≤1000*1000000^40 := by decide +kernel
    exact Nat.le_trans bad (Nat.mul_le_mul_left 1000 h)
  have small := nat_div_le_rational q (1000*R^40) (by omega)
  have Dpos : 0<((1000*R^40:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  have cap : (q:Rat)/((1000*R^40:Nat):Rat)≤(q:Rat)/100000000 := by
    apply Rat.le_of_mul_le_mul_right _ Dpos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt Dpos)]
    have DN' := Rat.natCast_le_natCast.mpr DN
    have m := Rat.mul_le_mul_of_nonneg_left DN'
      (Rat.mul_nonneg q0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel : (0:Rat)<100000000))))
    change (q:Rat)/100000000*100000000≤(q:Rat)/100000000*((1000*R^40:Nat):Rat) at m
    rw [Rat.div_mul_cancel (by decide +kernel : (100000000:Rat)≠0)] at m
    exact m
  have a := Rat.le_trans small cap
  have bq := Rat.natCast_le_natCast.mpr sized
  push_cast at bq
  change (extra.length:Rat)≤(b:Rat)/5000000 at guardBound
  change (199:Rat)/200*((1:Rat)/1000)*(q:Rat)≤_ at mask
  refine ⟨fresh,?_⟩
  change Q.minDenom read.pool≤(options Q (.owners C.owners) E step).length
  rw [denom]
  apply sample_denom_fits
  change (99:Rat)/100*((1:Rat)/1000)*(q:Rat)≤_
  grind

namespace PrefixBills
variable {F : Family b} {p r : Nat} {Q : SampleFactorial.PoolLayout b p}
  {mode : Mode b} {S E : Ledger F r} {W : List (Task F p r)} {xs : List (Fin b)}

abbrev OriginalId (F : Family b) := (i : Fin b) × Fin (F i).order

def id (s : Task F p r) : OriginalId F := ⟨s.read.guest,s.original⟩

theorem ids_nodup (run : Trace Q mode S W xs E) : (W.map id).Nodup := by
  induction run with
  | done => simp
  | step curr step rest ro a xs E tail ih =>
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro hm
    obtain ⟨late,lm,same⟩ := List.mem_map.mp hm
    have old := tail.no_seed_task late lm
    have live : step.original∈(next Q mode curr step ro a).block.live step.read.guest :=
      (one Q mode curr step ro a).recorded.liveHere ▸ List.mem_cons_self
    let seen (q : OriginalId F) : Prop := q.2∈(next Q mode curr step ro a).block.live q.1
    have t : seen (id step) := live
    exact old (Eq.mpr (congrArg seen same) t)

private def ledger (U : (i : Fin b)→List (Fin (F i).order)) : List (OriginalId F) :=
  (List.finRange b).flatMap fun i => (U i).map (Sigma.mk i)

private theorem ledger_nodup (U : (i : Fin b)→List (Fin (F i).order))
    (nd : ∀ i,(U i).Nodup) : (ledger U).Nodup := by
  unfold ledger
  change List.Pairwise (fun a b => a≠b) _
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun x y ne eq => ne (eq_of_heq (Sigma.mk.inj eq).2)) (nd i)
  · apply (List.nodup_finRange b).imp
    intro i j diff x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact fun e => diff (congrArg Sigma.fst e)

theorem native_bill_of_ids (distinct : (W.map id).Nodup) (row : Fin r)
    (U : (i : Fin b)→List (Fin (F i).order)) (nd : ∀ i,(U i).Nodup)
    (w : OriginalId F→Nat)
    (paid : ∀ s∈W,0<s.increment row→s.original∈U s.read.guest ∧ s.increment row≤w (id s))
    (bound : Rat) (counted : ∀ i,rowMass (U i) (fun z => (w ⟨i,z⟩:Rat))≤bound) :
    (mass W (fun s => s.increment row):Rat)≤(b:Rat)*bound := by
  let take := W.filter (fun s => decide (0<s.increment row))
  let A := take.map id
  let c (s : Task F p r) : Rat := (s.increment row:Rat)
  let wr (z : OriginalId F) : Rat := (w z:Rat)
  have ndA : A.Nodup := by
    unfold A take
    exact ((List.filter_sublist (l := W) (p := fun s => decide (0 < s.increment row))).map id).nodup distinct
  have subset : A⊆ledger U := by
    intro x xm
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp xm
    obtain ⟨hm,positive⟩ := List.mem_filter.mp sm
    have p := (paid s hm (of_decide_eq_true positive)).1
    exact List.mem_flatMap.mpr ⟨s.read.guest,List.mem_finRange _,List.mem_map.mpr ⟨s.original,p,rfl⟩⟩
  have h : rowMass take c = rowMass W c := by
    rw [rowMass_filter]
    apply rowMass_congr
    intro s _
    by_cases pos : 0<s.increment row
    · simp [pos]
    · have e : s.increment row=0 := by omega
      simp [c,e]
  have le := rowMass_le take c (fun s => wr (id s)) (fun s sm => by
    obtain ⟨hm,positive⟩ := List.mem_filter.mp sm
    exact Rat.natCast_le_natCast.mpr (paid s hm (of_decide_eq_true positive)).2)
  change rowMass take c≤rowMass take (fun s => wr (id s)) at le
  have right : rowMass A wr=rowMass take (fun s => wr (id s)) := rowMass_map take id wr
  rw [h,←right] at le
  have mid := SiteInventory.mass_subset ndA (ledger_nodup U nd) subset wr (fun _ _ => Rat.natCast_nonneg)
  have top : rowMass (ledger U) wr≤(b:Rat)*bound := by
    unfold ledger
    rw [SampleFactorial.rowMass_flatMap]
    have h₁ := rowMass_le (List.finRange b) (fun i => rowMass ((U i).map (Sigma.mk i)) wr) (fun _ => bound)
      (fun i _ => by rw [rowMass_map]; exact counted i)
    rw [rowMass_const,List.length_finRange,Rat.mul_comm bound] at h₁
    exact h₁
  rw [←Weighted.Hybrid.TinyTape.rowMass_nat W (fun s => s.increment row)]
  exact Rat.le_trans le (Rat.le_trans mid top)

theorem native_bill_le (run : Trace Q mode S W xs E) (row : Fin r)
    (U : (i : Fin b)→List (Fin (F i).order)) (nd : ∀ i,(U i).Nodup)
    (w : OriginalId F→Nat)
    (paid : ∀ s∈W,0<s.increment row→s.original∈U s.read.guest ∧ s.increment row≤w (id s))
    (bound : Rat) (counted : ∀ i,rowMass (U i) (fun z => (w ⟨i,z⟩:Rat))≤bound) :
    (mass W (fun s => s.increment row):Rat)≤(b:Rat)*bound :=
  native_bill_of_ids (ids_nodup run) row U nd w paid bound counted

/-- Charge the degree guard to the entire actual induced-core
handshake, never to a guessed count of tasks or hosts. -/
theorem degree_bill_of_ids (distinct : (W.map id).Nodup) (row : Fin r) (T : Nat)
    (core : ∀ i,(F i).coreCount≤T)
    (paid : ∀ s∈W,s.original∈(F s.read.guest).coreLabels ∧
      s.increment row≤(F s.read.guest).coreGraph.degree s.original) :
    mass W (fun s => s.increment row)≤2*b*T := by
  have h := native_bill_of_ids distinct row (fun i => (F i).coreLabels)
    (fun i => (List.nodup_finRange _).filter _)
    (fun z => (F z.1).coreGraph.degree z.2)
    (fun s sm _ => paid s sm) (2*(T:Rat)) (fun i => by
      rw [Weighted.Hybrid.TinyTape.rowMass_nat]
      have sum := (F i).coreGraph.degree_sum (F i).coreLabels ((List.nodup_finRange _).filter _)
        (fun e em => (((F i).graph.mem_induce (F i).coreLabels e).mp em).2)
      change mass (F i).coreLabels (F i).coreGraph.degree=2*(F i).coreGraph.edges.length at sum
      rw [sum,Rat.natCast_mul]
      have ed : (F i).coreGraph.edges.length≤T := by
        by_cases empty : (F i).coreLabels=[]
        · rw [empty] at sum
          simp [mass] at sum
          omega
        · obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil _ empty
          have t := (F i).core_edge_count xm
          have q := core i
          omega
      exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr ed) Rat.natCast_nonneg)
  apply Rat.natCast_le_natCast.mp
  push_cast
  rw [Rat.mul_comm (2:Rat) (b:Rat),Rat.mul_assoc]
  exact h

theorem degree_bill (run : Trace Q mode S W xs E) (row : Fin r) (T : Nat)
    (core : ∀ i,(F i).coreCount≤T)
    (paid : ∀ s∈W,s.original∈(F s.read.guest).coreLabels ∧
      s.increment row≤(F s.read.guest).coreGraph.degree s.original) :
    mass W (fun s => s.increment row)≤2*b*T :=
  degree_bill_of_ids (ids_nodup run) row T core paid

variable {S E : Ledger F 3} {W : List (Task F p 3)}

theorem native_bad_bill (run : Trace Q mode S W xs E) (T : Nat)
    (core : ∀ i,(F i).coreCount≤T)
    (paid : ∀ s∈W,s.original∈(F s.read.guest).coreLabels ∧
      s.increment 2≤(F s.read.guest).coreGraph.degree s.original) :
    mass W (fun s => s.increment 2)≤2*b*T := degree_bill run 2 T core paid

/-- A certified per-original-guest sample roster pays all its accepted
prefix draws. Positive charges cannot leave that roster or occur twice. -/
theorem native_sample_bill (run : Trace Q mode S W xs E) (t : Rat)
    (U : (i : Fin b)→List (Fin (F i).order)) (nd : ∀ i,(U i).Nodup)
    (paid : ∀ s∈W,0<s.increment 1→
       s.original∈U s.read.guest ∧ s.increment 1≤tipCount (F s.read.guest) s.original)
    (counted : ∀ i,rowMass (U i) (fun u => (tipCount (F i) u:Rat))≤((2:Rat)/10000000000)*t) :
    (mass W (fun s => s.increment 1):Rat)≤(b:Rat)*((2:Rat)/10000000000)*t := by
  simpa only [Rat.mul_assoc] using (native_bill_le run 1 U nd
    (fun z => tipCount (F z.1) z.2) paid _ counted)

end PrefixBills

end BHPT.SmallCore.DiffuseOwner
