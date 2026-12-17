module
public import BHPT.SmallCoreDiffuseGuardedSample

@[expose] public section

/-! The used-edge degree is bounded by exactly the native core degrees
planted at a host. Good degrees are priced by actual planted tips;
bad degrees remain in the carried bank. -/
namespace BHPT.SmallCore.BlockEligibility.Chronology.Trace
open SafePairs
variable {F : Family b} {p r : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
variable {S E : Ledger F r} {L : List (Task F p r)} {xs : List (Fin b)}

theorem actualDegreeGrowth (run : Trace P mode S L xs E) (x : Fin b) :
    E.block.coreDegreeLoad x=S.block.coreDegreeLoad x+mass L
      (fun s => if (E.block.placement s.read.guest).image s.original=x
        then (F s.read.guest).coreGraph.degree s.original else 0) := by
  induction run with
  | done => simp [mass]
  | step S step K ok a _ E rem ih =>
    let recorded := (one P mode S step ok a).recorded
    have live : step.original∈(next P mode S step ok a).block.live step.read.guest :=
      recorded.liveHere ▸ List.mem_cons_self
    have addr : (E.block.placement step.read.guest).image step.original=a.val :=
      (rem.keeps_original _ _ live).2.trans recorded.newImage
    rw [ih]
    change recorded.next.coreDegreeLoad x+_=_
    rw [recorded.load_update]
    simp only [mass,List.map_cons,List.sum_cons,addr,Nat.add_assoc]
    by_cases h : x=a.val
    · simp [h]
    · have reverse : a.val≠x := fun c => h c.symm
      simp [h,reverse]

end BHPT.SmallCore.BlockEligibility.Chronology.Trace

namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted.Hybrid.TinyTape
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def goodFlagNative (s : Task F 21 3) : Bool :=
  good (F s.read.guest) (A.root s.read.guest) (C.initial.live s.read.guest)
    (exactMean F/(T:Rat)) ((R:Rat)^4) s.original

noncomputable def goodBook (X : Ledger F 3) (W : List (Task F 21 3)) (take : Task F 21 3→Bool)
    (x : Fin b) : Nat :=
  mass W (fun s => if take s && A.goodFlagNative s &&
      decide ((X.block.placement s.read.guest).image s.original=x)
    then tipCount (F s.read.guest) s.original else 0)

private theorem good_rate (t0 : 0<exactMean F) (T0 : 0<T) (s : Task F 21 3)
    (ok : A.goodFlagNative s=true) :
    ((F s.read.guest).coreGraph.degree s.original:Rat)≤
      ((R:Rat)^4*(T:Rat)/exactMean F)*(tipCount (F s.read.guest) s.original:Rat) := by
  have q := (of_decide_eq_true ok).1
  let t := exactMean F
  let d := ((F s.read.guest).coreGraph.degree s.original:Rat)
  let w := (tipCount (F s.read.guest) s.original:Rat)
  have Tp : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr T0
  have v := Rat.mul_le_mul_of_nonneg_right q
    (Rat.mul_nonneg (Rat.le_of_lt Tp) (Rat.le_of_lt (Rat.inv_pos.mpr t0)))
  have one : (t/(T:Rat))*((T:Rat)/t)=1 := by
    change t/(T:Rat)*((T:Rat)*t⁻¹)=1
    rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt Tp)]
    exact Rat.mul_inv_cancel t (Rat.ne_of_gt t0)
  calc
    d = ((t/(T:Rat))*((T:Rat)/t))*d := by rw [one,Rat.one_mul]
    _ = (t/(T:Rat)*d)*((T:Rat)/t) := by grind
    _ ≤ (((R:Rat)^4)*w)*((T:Rat)/t) := v
    _ = ((R:Rat)^4*(T:Rat)/t)*w := by grind

private theorem booked_degree_exact (s : Task F 21 3) :
    (A.bookedTask ip s).increment 0=
      if A.goodFlagNative s then 0 else (F s.read.guest).coreGraph.degree s.original := rfl

private theorem booked_fixed (L : List (Task F 21 3)) (actual : A.Native ip L) :
    L.map (A.bookedTask ip)=L := by
  apply Eq.trans _ (List.map_id L)
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,um,rfl⟩ := actual s sm
  rfl

theorem good_and_bad_degree (t0 : 0<exactMean F) (T0 : 0<T)
    (X : Ledger F 3) (W : List (Task F 21 3)) (x : Fin b) :
    (mass W (fun s => if (X.block.placement s.read.guest).image s.original=x
        then (F s.read.guest).coreGraph.degree s.original else 0):Rat)≤
      ((R:Rat)^4*(T:Rat)/exactMean F)*(A.goodBook X W (fun _ => true) x:Rat)+
      (bookAt X.block (W.map (A.bookedTask ip)) 0 x:Rat) := by
  let good := fun s : Task F 21 3 => if A.goodFlagNative s &&
      decide ((X.block.placement s.read.guest).image s.original=x)
    then tipCount (F s.read.guest) s.original else 0
  let bad := fun s : Task F 21 3 => if (X.block.placement s.read.guest).image s.original=x
    then (A.bookedTask ip s).increment 0 else 0
  let factor := (R:Rat)^4*(T:Rat)/exactMean F
  have equality : bookAt X.block (W.map (A.bookedTask ip)) 0 x=mass W bad := by
    induction W with
    | nil => rfl
    | cons s L ih =>
      change updated (bookAt X.block _) _ _ 0 x=_
      rw [updated,ih]
      change mass L bad+(if x=(X.block.placement s.read.guest).image s.original
        then (A.bookedTask ip s).increment 0 else 0)=bad s+mass L bad
      simp [bad,eq_comm,Nat.add_comm]
  rw [equality]
  have le := rowMass_le W
    (fun s => if (X.block.placement s.read.guest).image s.original=x
       then ((F s.read.guest).coreGraph.degree s.original:Rat) else 0)
    (fun s => factor*(good s:Rat)+(bad s:Rat)) (fun s _ => by
      by_cases here : (X.block.placement s.read.guest).image s.original=x
      · cases hg : A.goodFlagNative s
        · rw [ite_eq_left here]
          simp [good,bad,booked_degree_exact,here,hg,Rat.zero_add,Rat.mul_zero]
        · have d := A.good_rate t0 T0 s hg
          simpa [good,bad,booked_degree_exact,here,hg,Rat.add_zero,factor] using d
      · simp [good,bad,here,Rat.zero_add,Rat.mul_zero])
  rw [rowMass_add,rowMass_scale,rowMass_nat,rowMass_nat] at le
  have left : rowMass W (fun s => if (X.block.placement s.read.guest).image s.original=x
       then ((F s.read.guest).coreGraph.degree s.original:Rat) else 0)=
       (mass W (fun s => if (X.block.placement s.read.guest).image s.original=x
          then (F s.read.guest).coreGraph.degree s.original else 0):Rat) := by
    rw [←rowMass_nat]
    apply rowMass_congr
    intro s _
    split <;> simp
  rw [left] at le
  have g : A.goodBook X W (fun _ => true) x=mass W good := by
    simp [goodBook,good]
  rw [g]
  exact le

private theorem sample_goodBook_eq
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Q m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X) (x : Fin b) :
    A.goodBook X A.tasks (fun _ => true) x=X.usage 1 x := by
  rw [native_trace_actual_charge sample 1 x]
  change mass _ _=0+_
  rw [Nat.zero_add]
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
  have ne : (1:Fin 3)≠0 := by decide
  by_cases addr : (X.block.placement i).image u=x <;>
  cases goodNow : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u <;>
    simp [goodFlagNative,task,sampleTask,read,ne,goodNow,addr]

private theorem sample_local_load
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Q m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (t0 : 0<exactMean F) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (x : Fin b) : (A.goodBook X A.tasks (fun _ => true) x:Rat)≤(11:Rat)/1000*exactMean F := by
  have native (s : Task F 21 3) (sm : s∈A.tasks) : SampleBankRule (exactMean F) T R s := by
    obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
    have h := (A.prefix_core i u um).1
    have edge := (F i).core_edge_count h
    have cs := core i
    have d : (F i).coreGraph.degree u≤T := Nat.le_trans (List.length_filter_le _ _) (by omega)
    have w := tip i u h
    have small := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt t0)
    apply sampleTask_rule (exactMean F) t0 T R T0 (A.read i u) (A.root i) u _ d
    change (tipCount (F i) u:Rat)≤exactMean F/1000
    grind
  rw [A.sample_goodBook_eq sample]
  exact (SampleBank.actual_guard_cap sample _ (Rat.le_of_lt t0) T R native
    (samplePressure_start _ (Rat.le_of_lt t0) T R) x).1

/-- The degree bound consumes the actual observed total good load, not
expected load. It allows 60,000 times the mean to make the geometric
degree bound insensitive to tight concentration constants. -/
theorem paid_physical_degree
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3} {st pt : List (Fin b)}
    {L : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (later : Trace Qp (.owners C.owners) (A.carriedLedger ip X) L pt E) (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (bad : ∀ x,E.usage 0 x≤10000001*T)
    (goodPaid : ∀ x,(A.goodBook E L (fun _ => true) x:Rat)≤59999*exactMean F) :
    ∀ x,E.block.used.degree x≤K R*T := by
  have core_s : ∀ s∈A.tasks,s.original∈(F s.read.guest).coreLabels := fun s sm => by
    obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
    exact (A.prefix_core _ _ um).1
  have core_l : ∀ s∈L,s.original∈(F s.read.guest).coreLabels := fun s sm => by
    obtain ⟨i,u,um,rfl⟩ := actual s sm
    exact (order_iff _ _ _ _ |>.mp um).1
  have initCharged : C.initial.Charged := by
    intro e hm
    rw [C.safe_start.2.2.2] at hm
    cases hm
  have charged := later.charged (sample.charged initCharged)
  have live := later.live_core (sample.live_core (fun i u um => (C.initial_core i u um).1) core_s) core_l
  have cap (i) (u : Fin (F i).order) (um : u∈(F i).coreLabels) : (F i).coreGraph.degree u≤T := by
    have e := (F i).core_edge_count um
    have c := core i
    exact Nat.le_trans (List.length_filter_le _ _) (by omega)
  intro x
  have initial := Rat.natCast_le_natCast.mpr (C.initial_degree_load x T cap)
  have g := A.sample_local_load sample t0 T0 ρtiny core tip x
  have e := goodPaid x
  have es := A.good_and_bad_degree ip t0 T0 X A.tasks x
  have el := A.good_and_bad_degree ip t0 T0 E L x
  rw [A.booked_fixed ip L actual] at el
  change _≤_+((A.carriedLedger ip X).usage 0 x:Rat) at es
  have localBook (D : State F) (W : List (Task F 21 3)) (j : Fin 3) :
      bookAt D W j x=mass W (fun s => if (D.placement s.read.guest).image s.original=x then s.increment j else 0) := by
    induction W with
    | nil => rfl
    | cons s W ih =>
      simp only [bookAt,updated,ih,mass,List.map_cons,List.sum_cons]
      rw [Nat.add_comm]
      by_cases eq : x=(D.placement s.read.guest).image s.original
      · simp [eq]
      · have rev : (D.placement s.read.guest).image s.original≠x := fun h => eq h.symm
        simp [eq,rev]
  rw [localBook] at el
  have bank := congrArg (fun v : Nat => (v:Rat)) (native_trace_actual_charge later 0 x)
  have degA := congrArg (fun v : Nat => (v:Rat)) (sample.actualDegreeGrowth x)
  have degB := congrArg (fun v : Nat => (v:Rat)) (later.actualDegreeGrowth x)
  have Dle := Rat.natCast_le_natCast.mpr (bad x)
  push_cast at bank degA degB initial Dle
  let q := exactMean F
  let f := (R:Rat)^4*(T:Rat)/q
  have f0 : 0≤f := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg) Rat.natCast_nonneg)
    (Rat.le_of_lt (Rat.inv_pos.mpr t0))
  have phys : (E.block.coreDegreeLoad x:Rat)≤f*(60000*q)+(10000009:Rat)*(T:Rat) := by
    have both : (A.goodBook X A.tasks (fun _ => true) x:Rat)+
      (A.goodBook E L (fun _ => true) x:Rat)≤60000*q := by
      unfold q
      grind
    have price := Rat.mul_le_mul_of_nonneg_left both f0
    rw [Rat.mul_add] at price
    change _≤f*(A.goodBook X A.tasks (fun _ => true) x:Rat)+_ at es
    change _≤f*(A.goodBook E L (fun _ => true) x:Rat)+_ at el
    change (E.block.coreDegreeLoad x:Rat)=(X.block.coreDegreeLoad x:Rat)+_ at degB
    grind
  have ratio : f*(60000*q)=60000*(R:Rat)^4*(T:Rat) := by
    have v : f*q=(R:Rat)^4*(T:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt t0)
    grind
  rw [ratio] at phys
  have p4 : 10000009≤R^4 := by
    exact Nat.le_trans (by decide +kernel : 10000009≤1000000^4) (Nat.pow_le_pow_left big 4)
  have p5 : 60001*R^4≤R^5 := by
    have h := Nat.mul_le_mul_right (R^4) (show 60001≤R by omega)
    simpa only [Nat.pow_succ,Nat.mul_comm] using h
  have p10 : R^5≤K R := Nat.pow_le_pow_right (by omega) (by decide)
  have rates : 60000*R^4+10000009≤K R := by
    apply Nat.le_trans _ (Nat.le_trans p5 p10)
    rw [show (60001:Nat)=60000+1 by decide,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left p4 _
  have scale := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_right T rates)
  push_cast at scale
  have bound : (E.block.coreDegreeLoad x:Rat)≤((K R*T:Nat):Rat) := by
    push_cast
    grind
  exact Nat.le_trans (E.block.used_degree_from_live charged live x) (Rat.natCast_le_natCast.mp bound)


private noncomputable def goodLoadEntry (take : Task F 21 3→Bool) (s : Task F 21 3) :
    Task F 21 3 :=
  ⟨s.read,s.original,fun _ => if take s && A.goodFlagNative s then tipCount (F s.read.guest) s.original else 0,
    [],fun _ => 0⟩

/-- Even without the per-cell concentration stock, the full original
whole-block tip inventory controls each observed good subtype. -/
theorem goodBook_stock {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X E : Ledger F 3}
    {L : List (Task F 21 3)} {xs : List (Fin b)} (run : Trace Q m X L xs E)
    (actual : A.Native ip L) (take : Task F 21 3→Bool)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    rowMass (List.finRange b) (fun x => (A.goodBook E L take x:Rat))≤
      (b:Rat)*((101:Rat)/100*exactMean F) := by
  let pay := L.map (A.goodLoadEntry take)
  have nd : (pay.map PrefixBills.id).Nodup := by
    have ids := PrefixBills.ids_nodup run
    rwa [show pay.map PrefixBills.id=L.map PrefixBills.id by unfold pay; rw [List.map_map]; rfl]
  have full := PrefixBills.native_bill_of_ids nd 0
    (fun i => (F i).coreLabels) (fun i => (List.nodup_finRange _).filter _)
    (fun z => tipCount (F z.1) z.2) (fun s sm _ => by
      obtain ⟨z,zm,rfl⟩ := List.mem_map.mp sm
      obtain ⟨i,u,um,rfl⟩ := actual z zm
      refine ⟨(order_iff _ _ _ _ |>.mp um).1,?_⟩
      unfold goodLoadEntry
      split <;> simp [PrefixBills.id])
    ((101:Rat)/100*exactMean F) (fun i => by
      rw [rowMass_nat]
      have e := tip_partition (F i) (sizes i)
      have h : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
      exact Rat.le_trans (Rat.natCast_le_natCast.mpr h) (upper i))
  have same (x : Fin b) : A.goodBook E L take x=bookAt E.block pay 0 x := by
    change A.goodBook E L take x=bookAt E.block (L.map (A.goodLoadEntry take)) 0 x
    clear full nd pay actual run
    induction L with
    | nil => rfl
    | cons v V ih =>
      have left : A.goodBook E (v::V) take x=
          (if take v && A.goodFlagNative v &&
            decide ((E.block.placement v.read.guest).image v.original=x)
           then tipCount (F v.read.guest) v.original else 0)+A.goodBook E V take x := rfl
      rw [left,ih]
      simp only [List.map_cons,bookAt,updated,Nat.add_comm]
      simp only [goodLoadEntry]
      by_cases here : (E.block.placement v.read.guest).image v.original=x
      · simp [here]
      · have rev : x≠(E.block.placement v.read.guest).image v.original := fun h => here h.symm
        simp [here,rev]
  rw [rowMass_congr _ _ _ (fun x _ => congrArg (fun v : Nat => (v:Rat)) (same x)),rowMass_nat]
  change (total (bookAt E.block pay) 0:Rat)≤_
  rwa [total_bookAt]

/-- The least adjusted load on a .95σq menu is below 24,000t
even when other types interleave. No stochastic concentration is
used for this coarse deterministic guard. -/
theorem good_greedy_before
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X E : Ledger F 3}
    {L : List (Task F 21 3)} {xs : List (Fin b)}
    (run : Trace Q m X L xs E) (actual : A.Native ip L) (take : Task F 21 3→Bool)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (t0 : 0<exactMean F) (b0 : 0<b) (q : Nat) (sized : b≤22*q)
    (menu : List (Fin b)) (nd : menu.Nodup)
    (many : (95:Rat)/100*((1:Rat)/1000)*(q:Rat)≤(menu.length:Rat))
    (pick : Fin b) (adjust : Fin b→Rat) (adj_lo : ∀ x,-exactMean F≤adjust x)
    (adj_hi : ∀ x,adjust x≤exactMean F)
    (minimizes : ∀ x∈menu,(A.goodBook E L take pick:Rat)+adjust pick≤
      (A.goodBook E L take x:Rat)+adjust x) :
    (A.goodBook E L take pick:Rat)<24000*exactMean F := by
  let t := exactMean F
  by_cases low : (A.goodBook E L take pick:Rat)<24000*t
  · exact low
  · have high := Rat.not_lt.mp low
    have stock := A.goodBook_stock ip run actual take sizes upper
    let p (x : Fin b) := (A.goodBook E L take x:Rat)
    have point (x : Fin b) (xm : x∈menu) : 23998*t≤p x := by
      have es := minimizes x xm
      have u := adj_hi x
      have l := adj_lo pick
      unfold p t at *
      grind
    have bulk := rowMass_le menu (fun _ => 23998*t) p point
    have inclusion := SiteInventory.mass_subset nd (List.nodup_finRange _) (fun _ _ => List.mem_finRange _) p
      (fun x _ => Rat.natCast_nonneg (a:=A.goodBook E L take x))
    rw [rowMass_const] at bulk
    have line := Rat.le_trans bulk (Rat.le_trans inclusion stock)
    have sz := Rat.natCast_le_natCast.mpr sized
    push_cast at sz
    have factor : (b:Rat)*(95/2200000)≤(menu.length:Rat) := by grind
    have takeMin := Rat.mul_le_mul_of_nonneg_right factor
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤23998) (Rat.le_of_lt t0))
    rw [Rat.mul_comm (23998*t)] at line
    have over := Rat.le_trans takeMin line
    have pos := Rat.mul_pos (Rat.natCast_pos.mpr b0) t0
    exfalso
    unfold t at *
    grind


theorem goodBook_update {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X E : Ledger F 3}
    {L : List (Task F 21 3)} {xs : List (Fin b)} (run : Trace Q m X L xs E)
    (take : Task F 21 3→Bool) (task : Task F 21 3)
    (okay : ready Q m E task) (a : {x // x∈options Q m E task}) (x : Fin b) :
    A.goodBook (next Q m E task okay a) (L++[task]) take x=A.goodBook E L take x+
      (if take task && A.goodFlagNative task && decide (a.val=x)
       then tipCount (F task.read.guest) task.original else 0) := by
  let record := (one Q m E task okay a).recorded
  unfold goodBook mass
  rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  have oneEq : ((next Q m E task okay a).block.placement task.read.guest).image task.original=a.val :=
    record.newImage
  rw [oneEq]
  apply congrArg (fun v : Nat => v+_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  have old : ((next Q m E task okay a).block.placement s.read.guest).image s.original=
      (E.block.placement s.read.guest).image s.original :=
    record.oldImages _ _ (run_task_live run s sm)
  rw [old]

private theorem goodBook_split (E : Ledger F 3) (L : List (Task F 21 3)) (take : Task F 21 3→Bool) (x : Fin b) :
    A.goodBook E L (fun _ => true) x=A.goodBook E L take x+A.goodBook E L (fun s => !take s) x := by
  unfold goodBook
  rw [←mass_add]
  apply congrArg (fun v => mass L v)
  funext s
  cases h : take s <;> simp [h]

def TwoGoodCaps (A : Plan C 21 T R) (E : Ledger F 3) (L : List (Task F 21 3))
    (take : Task F 21 3→Bool) : Prop :=
  ∀ x,(A.goodBook E L take x:Rat)≤25000*exactMean F ∧
    (A.goodBook E L (fun s => !take s) x:Rat)≤25000*exactMean F

/-- One chosen good label respects the proof's stopped/least choice.
Bad labels are paid by the carried bad bank independently. -/
def GoodChoice (E : Ledger F 3) (L : List (Task F 21 3))
    (take : Task F 21 3→Bool) (tiny : Bool)
    (task : Task F 21 3) (menu : List (Fin b)) (q : Nat) (a : Fin b) : Prop :=
  A.goodFlagNative task=true→
    if tiny && take task then
      ∀ x,(A.goodBook E L take x:Rat)≤4*exactMean F
    else
      menu.Nodup ∧ (95:Rat)/100*((1:Rat)/1000)*(q:Rat)≤(menu.length:Rat) ∧ b≤22*q ∧
      ∃ adj : Fin b→Rat, (∀ x,-exactMean F≤adj x) ∧ (∀ x,adj x≤exactMean F) ∧
        ∀ x∈menu, (A.goodBook E L (fun z => take z==take task) a:Rat)+adj a≤
          (A.goodBook E L (fun z => take z==take task) x:Rat)+adj x

/-- The genuine updates, rather than a distributional statement, keep
both good rows below 25,000t. On the stopped random branch the
crossing move is included: it adds at most t to a row at most 4t. -/
theorem good_caps_keep {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X E : Ledger F 3}
    {L : List (Task F 21 3)} {xs : List (Fin b)} (run : Trace Q m X L xs E)
    (actual : A.Native ip L) (take : Task F 21 3→Bool) (tiny : Bool)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (t0 : 0<exactMean F) (b0 : 0<b)
    (task : Task F 21 3) (okay : ready Q m E task) (a : {x // x∈options Q m E task})
    (jump : (tipCount (F task.read.guest) task.original:Rat)≤exactMean F)
    (was : A.TwoGoodCaps E L take)
    (chosen : A.GoodChoice E L take tiny task (options Q m E task) (Q.poolSize task.read.pool) a.val) :
    A.TwoGoodCaps (next Q m E task okay a) (L++[task]) take := by
  intro x
  have l := A.goodBook_update run take task okay a x
  have r := A.goodBook_update run (fun s => !take s) task okay a x
  rw [l,r]
  by_cases pos : x=a.val
  · subst x
    by_cases go : A.goodFlagNative task=true
    · have h := chosen go
      cases tg : take task
      · simp [tg] at h
        obtain ⟨nd,many,sz,adj,lo,hi,least⟩ := h
        have eq : (fun z => take z==false)=(fun z => !take z) := by funext z; cases take z <;> rfl
        have mn : ∀ x∈options Q m E task,
            (A.goodBook E L (fun z => !take z) a.val:Rat)+adj a.val≤
            (A.goodBook E L (fun z => !take z) x:Rat)+adj x := by
          simpa only [eq] using least
        have b := A.good_greedy_before ip run actual _ sizes upper t0 b0 _ sz _ nd many _ adj lo hi mn
        simp [go,Rat.natCast_add]
        exact ⟨(was a.val).1,by grind⟩
      · cases ts : tiny
        · simp [tg,ts] at h
          obtain ⟨nd,many,sz,adj,lo,hi,least⟩ := h
          have eq : (fun z => take z==true)=take := by funext z; cases take z <;> rfl
          have mn : ∀ x∈options Q m E task,
              (A.goodBook E L take a.val:Rat)+adj a.val≤
              (A.goodBook E L take x:Rat)+adj x := by
            simpa only [eq] using least
          have b := A.good_greedy_before ip run actual _ sizes upper t0 b0 _ sz _ nd many _ adj lo hi mn
          simp [go,Rat.natCast_add]
          exact ⟨by grind,(was a.val).2⟩
        · simp [tg,ts] at h
          have b := h a.val
          simp [go,Rat.natCast_add]
          exact ⟨by grind,(was a.val).2⟩
    · have off := Bool.eq_false_iff.mpr go
      simpa [off,Bool.and_false] using was a.val
  · have off : a.val≠x := fun e => pos e.symm
    simpa [off] using was x


/-- Forward certificates retain selectors and stopped-state tests
that the plain original-vertex trace does not remember. -/
inductive GuardedGoodPrefix (Q : SampleFactorial.PoolLayout b 21)
    (m : Mode b) (X : Ledger F 3) (take : Task F 21 3→Bool) (tiny : Bool) :
    List (Task F 21 3)→List (Fin b)→Ledger F 3→Prop
  | start : GuardedGoodPrefix Q m X take tiny [] [] X
  | place {L : List (Task F 21 3)} {xs : List (Fin b)} {E : Ledger F 3}
      (old : GuardedGoodPrefix Q m X take tiny L xs E)
      (s : Task F 21 3) (ok : ready Q m E s) (a : {x // x∈options Q m E s})
      (choice : A.GoodChoice E L take tiny s (options Q m E s) (Q.poolSize s.read.pool) a.val) :
      GuardedGoodPrefix Q m X take tiny (L++[s]) (xs++[a.val]) (next Q m E s ok a)

private theorem append_trace
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X E D : Ledger F 3}
    {L K : List (Task F 21 3)} {xs ys : List (Fin b)}
    (a : Trace Q m X L xs E) (b : Trace Q m E K ys D) :
    Trace Q m X (L++K) (xs++ys) D := by
  induction a with
  | done => exact b
  | step S task rest ro selected x finish tail ih =>
    exact .step S task (rest++K) ro selected (x++ys) D (ih b)

theorem guarded_good_prefix_caps
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X E : Ledger F 3}
    {L : List (Task F 21 3)} {xs : List (Fin b)} {take : Task F 21 3→Bool} {tiny : Bool}
    (run : A.GuardedGoodPrefix Q m X take tiny L xs E)
    (actual : A.Native ip L) (sizes : ∀ i,2≤(F i).size)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (t0 : 0<exactMean F) (b0 : 0<b) (ρsmall : ρ≤(1:Rat)/2) :
    Trace Q m X L xs E ∧ A.TwoGoodCaps E L take := by
  induction run with
  | start =>
    have pp : 0≤(25000:Rat)*exactMean F := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt t0)
    exact ⟨.done X,fun _ => ⟨pp,pp⟩⟩
  | @place L xs E _ s ok a choice ih =>
    have was : A.Native ip L := fun r rm => actual r (List.mem_append_left _ rm)
    obtain ⟨old,caps⟩ := ih was
    have hs := actual s (List.mem_append_right _ List.mem_cons_self)
    have j : (tipCount (F s.read.guest) s.original:Rat)≤exactMean F := by
      obtain ⟨i,u,um,rfl⟩ := hs
      have h := tip i u (order_iff _ _ _ _ |>.mp um).1
      change (tipCount (F i) u:Rat)≤exactMean F
      have fee := Rat.mul_le_mul_of_nonneg_right ρsmall (Rat.le_of_lt t0)
      grind
    exact ⟨append_trace old (.step E s [] ok a [] _ (.done _)),
      A.good_caps_keep ip old was take tiny sizes upper t0 b0 s ok a j caps choice⟩

/-- All accepted prefixes, including the random crossing, meet the
physical degree cap. This uses only the guarded choice at each move;
concentration is needed later to find a word with no crossing and
good final loads, not for validity of the entered degree estimate. -/
theorem guarded_good_prefix_degree
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    {take : Task F 21 3→Bool} {tiny : Bool}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : A.GuardedGoodPrefix Qp (.owners C.owners) (A.carriedLedger ip X) take tiny L pt E)
    (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000) (b0 : 0<b)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage) :
    ∀ x,E.block.used.degree x≤K R*T := by
  obtain ⟨later,caps⟩ := A.guarded_good_prefix_caps ip run actual sizes upper tip t0 b0
    (Rat.le_trans ρtiny (by decide +kernel))
  have cb := A.local_caps_after_handover ip later actual sizes upper core tip initialBad
  apply A.paid_physical_degree ip sample later actual t0 T0 big ρtiny core tip
  · intro x
    have cd := (cb x).1
    rw [show (10000001:Nat)=10000000+1 by decide,Nat.add_mul,Nat.one_mul]
    exact cd
  · intro x
    rw [A.goodBook_split E L take x,Rat.natCast_add]
    obtain ⟨l,r⟩ := caps x
    have h := Rat.le_of_lt t0
    grind


open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells

/-- Close the degree-to-next-menu link by induction on the accepted
prefix, not by assuming the next placement already succeeded. Rooted
chronology and the next site's mask count are separate inputs. -/
theorem guarded_next_ready
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (books : Fin 21→WeightBook b)
    {Qs : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)} {take : Task F 21 3→Bool} {tiny : Bool}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : A.GuardedGoodPrefix (postLayout b large mask) (.owners C.owners)
      (A.carriedLedger ip X) take tiny L pt E)
    (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000) (b0 : 0<b)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (i : Fin b) (u : Fin (F i).order) (fresh : u∉E.block.live i)
    (history : (E.block.predecessorNames i u).length≤2001+2*R^2)
    (micro : 1000*R^100*T≤cellSize b (ip i u)) (sized : b≤22*cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let P := postLayout b large mask
    let step := A.postTask ip i u
    ready P (.owners C.owners) E step ∧
      (95:Rat)/100*sigma*(cellSize b (ip i u):Rat)≤
        ((options P (.owners C.owners) E step).length:Rat) := by
  obtain ⟨later,_⟩ := A.guarded_good_prefix_caps ip run actual sizes upper tip t0 b0
    (Rat.le_trans ρtiny (by decide +kernel))
  have degree := A.guarded_good_prefix_degree ip sample run actual t0 T0 big ρtiny b0
    sizes upper core tip initialBad
  exact A.carried_running_ready ip large mask books sample later actual t0 T0 big sizes upper core
    (fun i u um => (C.initial_core i u um).1) degree i u fresh history micro sized err check small

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
