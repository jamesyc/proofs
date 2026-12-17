module
public import BHPT.SmallCoreDiffusePostFirst
public import BHPT.SmallCoreDiffuseTotalGuard

@[expose] public section

/-! Every accepted later native site charges its original bad degrees,
children and leaves to the same host. All three guard costs are paid
by distinct original vertices, for any order of accepted placements. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps
open Weighted.Hybrid.TinyTape
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}

def floorCap (s : Rat) : Nat := s.floor.toNat

private theorem floorCap_bounds {s : Rat} (s0 : 0≤s) :
    (floorCap s:Rat)≤s ∧ s<((floorCap s:Rat)+1) := by
  have f0 : 0≤s.floor := Rat.le_floor_iff.mpr (by simpa using s0)
  unfold floorCap
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  refine ⟨Rat.floor_le s,?_⟩
  have f := Rat.lt_floor_add_one s
  rw [Rat.intCast_add] at f
  exact f

noncomputable def postTask (A : Plan C 21 T R)
    (ip : (i : Fin b)→Fin (F i).order→Fin 21) (i : Fin b) (u : Fin (F i).order) : Task F 21 3 :=
  let t := exactMean F
  let base := A.firstOrdinaryTask ip i u
  let isGood := good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u
  let cost : Fin 3→Nat := fun j => if j=0 then (F i).coreGraph.degree u else if j=1 then
    mass (children (F i) (A.root i) (C.initial.live i) u) (tipCount (F i)) else tipCount (F i) u
  ⟨base.read,u,fun j => if isGood then 0 else cost j,
    if isGood then [] else [0,1,2],
    fun j => if j=0 then 10000000*T else if j=1 then floorCap (10000000*t)
      else floorCap (10000000*t/(R:Rat)^4)⟩

private theorem postTask_charge_bounds (A : Plan C 21 T R)
    (ip : (i : Fin b)→Fin (F i).order→Fin 21) (i : Fin b) (u : Fin (F i).order) :
    (A.postTask ip i u).increment 0≤(F i).coreGraph.degree u ∧
    (A.postTask ip i u).increment 1≤mass (children (F i) (A.root i) (C.initial.live i) u) (tipCount (F i)) ∧
    (A.postTask ip i u).increment 2≤tipCount (F i) u := by
  have a : (1:Fin 3)≠0 := by decide
  have b : (2:Fin 3)≠0 := by decide
  have c : (2:Fin 3)≠1 := by decide
  simp only [postTask,a,b,c, ↓reduceIte]
  split <;> simp

private theorem guest_tip_total (i : Fin b) (size : 2≤(F i).size)
    (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    (mass (F i).coreLabels (tipCount (F i)):Rat)≤(101:Rat)/100*exactMean F := by
  have h := tip_partition (F i) size
  have m : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr m) upper

private theorem sharp_bad_total (A : Plan C 21 T R) (i : Fin b)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (size : 2≤(F i).size) (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : (F i).coreCount≤T) :
    rowMass (bad (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4))
      (w F i)≤4*exactMean F/(R:Rat)^4 := by
  let t := exactMean F
  let c := (R:Rat)^4
  have c0 : 0<c := Rat.pow_pos (Rat.natCast_pos.mpr r0)
  have tk : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr T0
  have dt : 0≤t/(T:Rat) := Rat.mul_nonneg (Rat.le_of_lt t0)
    (Rat.le_of_lt (Rat.inv_pos.mpr tk))
  obtain ⟨x,xm⟩ := core_root (F i) size
  have ed := (F i).core_edge_count xm
  have er : ((F i).coreGraph.edges.length:Rat)≤(T:Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  have dc := Rat.mul_le_mul_of_nonneg_left er dt
  rw [Rat.div_mul_cancel (Rat.ne_of_gt tk)] at dc
  have h := bad_weight_charge (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) c dt
  have tw := guest_tip_total i size upper
  apply Rat.le_of_mul_le_mul_right _ c0
  change _*c≤(4*t/c)*c
  rw [Rat.div_mul_cancel (Rat.ne_of_gt c0)]
  grind

private theorem overload_rat (B : Bank r b) (j : Fin r) (s bound k : Rat)
    (k0 : 0<k) (s0 : 0≤s) (sk : s=k)
    (mass : (total B j:Rat)≤bound*k) :
    ((overloaded B j (floorCap s)).length:Rat)≤bound := by
  let L := (overloaded B j (floorCap s)).length
  have h := (Nat.le_div_iff_mul_le (by omega : 0<floorCap s+1)).mp (overload_count B j (floorCap s))
  have c := Rat.natCast_le_natCast.mpr h
  push_cast at c
  have lower := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (floorCap_bounds s0).2)
    (Rat.natCast_nonneg (a:=L))
  have fee : (L:Rat)*k≤(total B j:Rat) := by rw [←sk]; exact Rat.le_trans lower c
  exact Rat.le_of_mul_le_mul_right (Rat.le_trans fee mass) k0

variable {Q : SampleFactorial.PoolLayout b 21} {mode : Mode b}
variable {S E : Ledger F 3} {L : List (Task F 21 3)} {xs : List (Fin b)}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

abbrev Native (L : List (Task F 21 3)) : Prop :=
  ∀ s∈L,∃ i u,u∈order (F i) (A.root i) (C.initial.live i) ∧ s=A.postTask ip i u

/-- Whole prefix totals: no cap or inherited stochastic estimate is
needed to earn the three marks. Increments are paid by true original
degree handshake, exclusive child sets, and all bad sites. -/
theorem post_bills_of_ids (distinct : (L.map PrefixBills.id).Nodup) (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) :
    mass L (fun s => s.increment 0)≤2*b*T ∧
    (mass L (fun s => s.increment 1):Rat)≤(b:Rat)*((101:Rat)/100*exactMean F) ∧
    (mass L (fun s => s.increment 2):Rat)≤(b:Rat)*(4*exactMean F/(R:Rat)^4) := by
  have l0 := PrefixBills.degree_bill_of_ids distinct 0 T core (fun s sm => by
    obtain ⟨i,u,um,rfl⟩ := actual s sm
    exact ⟨(order_iff _ _ _ _ |>.mp um).1,(A.postTask_charge_bounds ip i u).1⟩)
  refine ⟨l0,?_,?_⟩
  · apply PrefixBills.native_bill_of_ids distinct 1 (fun i => order (F i) (A.root i) (C.initial.live i))
      (fun _ => order_distinct _ _ _) (fun z =>
        mass (children (F z.1) (A.root z.1) (C.initial.live z.1) z.2) (tipCount (F z.1)))
    · intro s sm _
      obtain ⟨i,u,um,rfl⟩ := actual s sm
      exact ⟨um,(A.postTask_charge_bounds ip i u).2.1⟩
    · intro i
      have e (u : Fin (F i).order) : (mass (children (F i) (A.root i) (C.initial.live i) u)
          (tipCount (F i)):Rat)=futureWeight (F i) (A.root i) (C.initial.live i) u := by
        unfold futureWeight
        rw [rowMass_nat]
      rw [rowMass_congr _ _ _ (fun u _ => e u)]
      exact Rat.le_trans (future_weight_total (F i) (A.root i) (C.initial.live i) _
        (order_distinct _ _ _)) (guest_tip_total i (size i) (upper i))
  · apply PrefixBills.native_bill_of_ids distinct 2 (fun i => bad (F i) (A.root i) (C.initial.live i)
      (exactMean F/(T:Rat)) ((R:Rat)^4)) (fun _ => (order_distinct _ _ _).filter _)
      (fun z => tipCount (F z.1) z.2)
    · intro s sm pos
      obtain ⟨i,u,um,rfl⟩ := actual s sm
      refine ⟨List.mem_filter.mpr ⟨um,?_⟩,(A.postTask_charge_bounds ip i u).2.2⟩
      change (!good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u)=true
      cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
      · rfl
      · simp [postTask,h] at pos
    · intro i
      exact A.sharp_bad_total i t0 T0 r0 (size i) (upper i) (core i)

theorem post_bills (run : Trace Q mode S L xs E) (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) :
    mass L (fun s => s.increment 0)≤2*b*T ∧
    (mass L (fun s => s.increment 1):Rat)≤(b:Rat)*((101:Rat)/100*exactMean F) ∧
    (mass L (fun s => s.increment 2):Rat)≤(b:Rat)*(4*exactMean F/(R:Rat)^4) :=
  A.post_bills_of_ids ip (PrefixBills.ids_nodup run) actual t0 T0 r0 size upper core

theorem post_guard_loss_of_bills (B : Bank 3 b) (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (D : total B 0≤2*b*T)
    (P : (total B 1:Rat)≤(b:Rat)*((101:Rat)/100*exactMean F))
    (W : (total B 2:Rat)≤(b:Rat)*(4*exactMean F/(R:Rat)^4))
    (i : Fin b) (u : Fin (F i).order) :
    let step := A.postTask ip i u
    ((LoadCaps.guard B step.active step.cap).length:Rat)≤(b:Rat)/1000000 := by
  let t := exactMean F
  let R4 := (R:Rat)^4
  have R0 : 0<R4 := Rat.pow_pos (Rat.natCast_pos.mpr r0)
  have bn : (0:Rat)≤(b:Rat) := Rat.natCast_nonneg
  have degree :
      ((overloaded B 0 (10000000*T)).length:Rat)≤(b:Rat)/5000000 := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0<10000000*T+1)).mp
      (overload_count B 0 (10000000*T))
    have z := Rat.natCast_le_natCast.mpr (Nat.le_trans h D)
    push_cast at z
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr T0)
    have x0 : 0≤((overloaded B 0 (10000000*T)).length:Rat) := Rat.natCast_nonneg
    grind
  have ct : 0<(10000000:Rat)*t := Rat.mul_pos (by decide +kernel) t0
  have cw : 0<(10000000:Rat)*t/R4 := Rat.mul_pos ct (Rat.inv_pos.mpr R0)
  have child :
      ((overloaded B 1 (floorCap (10000000*t))).length:Rat)≤(b:Rat)/5000000 := by
    apply overload_rat B 1 _ _ _ ct (Rat.le_of_lt ct) rfl
    have line : (b:Rat)*(101/100*t)≤(b:Rat)/5000000*(10000000*t) := by grind
    exact Rat.le_trans P line
  have tips :
      ((overloaded B 2 (floorCap (10000000*t/R4))).length:Rat)≤(b:Rat)/2500000 := by
    apply overload_rat B 2 _ _ _ cw (Rat.le_of_lt cw) rfl
    change _≤(b:Rat)/2500000*(10000000*t/R4)
    have eqR : (b:Rat)*(4*t/R4)=(b:Rat)/2500000*(10000000*t/R4) := by
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ R0 <;>
      rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt R0),
        Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt R0)] <;> grind
    rw [←eqR]
    exact W
  have a : (1:Fin 3)≠0 := by decide
  have d : (2:Fin 3)≠0 := by decide
  have e : (2:Fin 3)≠1 := by decide
  cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
  · change ((LoadCaps.guard B (A.postTask ip i u).active (A.postTask ip i u).cap).length:Rat)≤_
    simp only [postTask,h,Bool.false_eq_true,↓reduceIte,LoadCaps.guard,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,a,d,e,Rat.natCast_add]
    change ↑(overloaded B 0 (10000000*T)).length+
      (↑(overloaded B 1 (floorCap (10000000*t))).length+
        ↑(overloaded B 2 (floorCap (10000000*t/R4))).length)≤(b:Rat)/1000000
    grind
  · simp [postTask,h,LoadCaps.guard]
    exact Rat.mul_nonneg bn (Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel)))

/-- The three post-sample bad guards exclude fewer than one millionth
of the entire host block, simultaneously on every actual prefix
starting with zero *post-sample* charges. Good rows lose none. -/
theorem post_guard_loss (run : Trace Q mode S L xs E) (actual : A.Native ip L)
    (zero : S.usage=fun _ _ => 0)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (i : Fin b) (u : Fin (F i).order) :
    let step := A.postTask ip i u
    ((LoadCaps.guard E.usage step.active step.cap).length:Rat)≤(b:Rat)/1000000 := by
  have eq (j : Fin 3) : total E.usage j=mass L (fun s => s.increment j) := by
    rw [run.total_charge,zero]
    simp [total,mass_const]
  obtain ⟨D,P,W⟩ := A.post_bills ip run actual t0 T0 r0 size upper core
  exact A.post_guard_loss_of_bills ip E.usage t0 T0 r0 (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) i u

private theorem post_row_kept (run : Trace Q mode S L xs E) (actual : A.Native ip L)
    (j : Fin 3) (threshold jump : Nat)
    (start : ∀ x,S.usage j x≤threshold+jump)
    (capEq : ∀ i u,(A.postTask ip i u).cap j=threshold)
    (increments : ∀ i u,u∈order (F i) (A.root i) (C.initial.live i)→
      (A.postTask ip i u).increment j≤jump) :
    ∀ x,E.usage j x≤threshold+jump := by
  induction run with
  | done => exact start
  | step S step rest ok a _ _ _ ih =>
    apply ih (fun s sm => actual s (List.mem_cons_of_mem _ sm))
    intro x
    change updated S.usage a.val step.increment j x≤threshold+jump
    by_cases eq : x=a.val
    · rw [eq,selected_increment]
      have valid := (S.block.allowed_iff step.read.guest step.original mode (step.base Q)
        (guard S.usage step.active step.cap) a.val).mp a.property
      obtain ⟨i,u,um,hs⟩ := actual step List.mem_cons_self
      have inc := increments i u um
      by_cases yes : j∈step.active
      · have prior : S.usage j a.val≤step.cap j := Nat.le_of_not_gt
          (fun lt => valid.2.2.2.1 ((guard_iff _ _ _ _).mpr ⟨j,yes,lt⟩))
        have capReal : step.cap j=threshold := (congrArg (fun q : Task F 21 3 => q.cap j) hs).trans (capEq i u)
        have incReal : step.increment j≤jump := (congrArg (fun q : Task F 21 3 => q.increment j) hs).symm ▸ inc
        rw [capReal] at prior
        exact Nat.add_le_add prior incReal
      · have z : step.increment j=0 := by
          rw [hs] at yes ⊢
          cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
          · exfalso
            apply yes
            simp only [postTask,h, Bool.false_eq_true, ↓reduceIte]
            exact List.mem_cons.mpr (by have k := j.isLt; simp only [List.mem_cons]; omega)
          · simp [postTask,h]
        rw [z,Nat.add_zero]
        exact start a.val
    · rw [other_unmoved _ _ _ _ _ eq]
      exact start x

/-- Actual pointwise overshoot caps propagate across any interleaving
of later weighted-good or deterministic-good placements and bad
placements. The initial bank may include earlier paid bad charges. -/
theorem post_local_caps (run : Trace Q mode S L xs E) (actual : A.Native ip L)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (start : ∀ x, S.usage 0 x≤10000000*T+T ∧
      S.usage 1 x≤floorCap (10000000*exactMean F)+floorCap ((101:Rat)/100*exactMean F) ∧
      S.usage 2 x≤floorCap (10000000*exactMean F/(R:Rat)^4)+floorCap (2*ρ*exactMean F)) :
    ∀ x,E.usage 0 x≤10000000*T+T ∧
      E.usage 1 x≤floorCap (10000000*exactMean F)+floorCap ((101:Rat)/100*exactMean F) ∧
      E.usage 2 x≤floorCap (10000000*exactMean F/(R:Rat)^4)+floorCap (2*ρ*exactMean F) := by
  have a : (1:Fin 3)≠0 := by decide
  have d : (2:Fin 3)≠0 := by decide
  have e : (2:Fin 3)≠1 := by decide
  have ran : ∀ (n : Nat) (s : Rat), (n:Rat)≤s→n≤floorCap s := by
    intro n s h
    have same : n≤s.floor.toNat := by
      have h' : (n:Int)≤s.floor := Rat.le_floor_iff.mpr h
      omega
    exact same
  have deg := A.post_row_kept ip run actual 0 (10000000*T) T
    (fun x => (start x).1) (fun _ _ => by simp [postTask]) (fun i u um => by
      have eq := (order_iff _ _ _ _ |>.mp um).1
      have h := (F i).core_edge_count eq
      have ct := core i
      exact Nat.le_trans (A.postTask_charge_bounds ip i u).1
        (Nat.le_trans (List.length_filter_le _ _) (by omega)))
  have ch := A.post_row_kept ip run actual 1 _
    (floorCap ((101:Rat)/100*exactMean F))
    (fun x => (start x).2.1) (fun _ _ => by simp [postTask,a]) (fun i u _ => by
      apply Nat.le_trans (A.postTask_charge_bounds ip i u).2.1
      apply ran
      have one := future_weight_total (F i) (A.root i) (C.initial.live i) [u] (by simp)
      change futureWeight (F i) (A.root i) (C.initial.live i) u+0≤_ at one
      rw [Rat.add_zero,futureWeight,rowMass_nat] at one
      exact Rat.le_trans one (guest_tip_total i (size i) (upper i)))
  have wt := A.post_row_kept ip run actual 2 _
    (floorCap (2*ρ*exactMean F))
    (fun x => (start x).2.2) (fun _ _ => by simp [postTask,d,e]) (fun i u um => by
      apply Nat.le_trans (A.postTask_charge_bounds ip i u).2.2
      exact ran _ _ (tip i u (order_iff _ _ _ _ |>.mp um).1))
  exact fun x => ⟨deg x,ch x,wt x⟩

open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells PaperPressure

theorem post_running_ready_from_guard (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (books : Fin 21→WeightBook b) {start current : Ledger F 3}
    (run : Trace (postLayout b large mask) (.owners C.owners) start L xs current)
    (actual : A.Native ip L) (big : 1000000≤R)
    (core : ∀ i,(F i).coreCount≤T) (startCore : start.block.LiveCore)
    (degree : ∀ x,current.block.used.degree x≤K R*T)
    (i : Fin b) (u : Fin (F i).order)
    (losses : ((LoadCaps.guard current.usage (A.postTask ip i u).active (A.postTask ip i u).cap).length:Rat)≤(b:Rat)/1000000)
    (fresh : u∉current.block.live i)
    (history : (current.block.predecessorNames i u).length≤2001+2*R^2)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (sized : b≤22*cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let q := cellSize b (ip i u)
    let step := A.postTask ip i u
    let O := options (postLayout b large mask) (.owners C.owners) current step
    ready (postLayout b large mask) (.owners C.owners) current step ∧
      (95:Rat)/100*sigma*(q:Rat)≤(O.length:Rat) := by
  let step := A.postTask ip i u
  let q := cellSize b (ip i u)
  let layout := postLayout b large mask
  let O := options layout (.owners C.owners) current step
  let G := LoadCaps.guard current.usage step.active step.cap
  change (G.length:Rat)≤(b:Rat)/1000000 at losses
  have live := run.live_core startCore (fun s sm => by
    obtain ⟨j,v,vm,rfl⟩ := actual s sm
    exact (order_iff _ _ _ _ |>.mp vm).1)
  have occ (j : Fin b) : (current.block.occupied j).length≤T :=
    Nat.le_trans (current.block.occupied_core_count live j) (core j)
  have prot := current.block.owners_ban_length i C.owners T 2000 8 occ
    (C.labels.owned_capacity C.design i) (fun x => Nat.le_of_eq (C.labels.roster_count C.design x))
  have count := current.block.side_budget i u (.owners C.owners) (step.base layout) G
    (step.base_nodup _) T G.length (T*8*2000) (2001+2*R^2) (K R*T)
    (occ i) prot history (fun x _ => Nat.le_trans (current.block.used_neighbors_degree_bound x) (degree x))
    (Nat.le_refl _)
  change (step.base layout).length≤O.length+T+T*8*2000+K R*T*(2001+2*R^2)+G.length at count
  have fee : T+T*8*2000+K R*T*(2001+2*R^2)≤PaperPressure.side R T := by
    unfold PaperPressure.side
    have e : T*8*2000=16000*T := by rw [Nat.mul_assoc,Nat.mul_comm T]
    rw [e,Nat.mul_comm (K R*T)]
    omega
  have room := Nat.le_trans fee (side_scale R T q big micro)
  have joint : (step.base layout).length≤O.length+q/(1000*R^40)+G.length := by omega
  have join := Rat.natCast_le_natCast.mpr joint
  push_cast at join
  have floor := base_mask_floor large mask books step err check small
  change (199:Rat)/200*sigma*(q:Rat)≤_ at floor
  have cost := core_loss_coarse R q big
  have sz := Rat.natCast_le_natCast.mpr sized
  push_cast at sz
  have paid : (95:Rat)/100*sigma*(q:Rat)≤(O.length:Rat) := by
    unfold sigma at *
    grind
  exact ⟨⟨fresh,post_fits large mask (ip i u) _ paid⟩,paid⟩

/-- Running paper palette bound, with all three extra bank exclusions
paid on an arbitrary accepted native prefix. The physical graph
degree and rooted predecessor bound are separate running obligations. -/
theorem post_running_ready (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (books : Fin 21→WeightBook b) {start current : Ledger F 3}
    (run : Trace (postLayout b large mask) (.owners C.owners) start L xs current)
    (actual : A.Native ip L) (zero : start.usage=fun _ _ => 0)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) (startCore : start.block.LiveCore)
    (degree : ∀ x,current.block.used.degree x≤K R*T)
    (i : Fin b) (u : Fin (F i).order)
    (fresh : u∉current.block.live i)
    (history : (current.block.predecessorNames i u).length≤2001+2*R^2)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (sized : b≤22*cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let q := cellSize b (ip i u)
    let step := A.postTask ip i u
    let O := options (postLayout b large mask) (.owners C.owners) current step
    ready (postLayout b large mask) (.owners C.owners) current step ∧
      (95:Rat)/100*sigma*(q:Rat)≤(O.length:Rat) := by
  have losses := A.post_guard_loss ip run actual zero t0 T0 (show 0<R by omega)
    size upper core i u
  exact A.post_running_ready_from_guard ip large mask books run actual big core startCore
    degree i u losses fresh history micro sized err check small

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
