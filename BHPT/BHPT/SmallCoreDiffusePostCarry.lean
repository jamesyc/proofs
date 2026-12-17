module
public import BHPT.SmallCoreDiffusePostGuards

@[expose] public section

/-! At the handover, retain all actual bad-site charges at their
original host. The sample and later phases share one original-ID
inventory despite using different draw laws and mask layouts. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps
open Weighted.Hybrid.TinyTape
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells PaperPressure
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}

variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def bookedTask (s : Task F 21 3) : Task F 21 3 :=
  A.postTask ip s.read.guest s.original

noncomputable def sampleBills : List (Task F 21 3) :=
  A.tasks.map (A.bookedTask ip)

/-- The actual final sample embedding determines which physical host
owes each earlier charge. Good sample sites have zero bad charges. -/
noncomputable def bookAt (S : State F) : List (Task F 21 3)→Bank 3 b
  | [] => fun _ _ => 0
  | s::rest => updated (bookAt S rest) ((S.placement s.read.guest).image s.original) s.increment

noncomputable def carriedLedger (E : Ledger F 3) : Ledger F 3 :=
  ⟨E.block,bookAt E.block (A.sampleBills ip)⟩

theorem carried_charge (E : Ledger F 3) (j : Fin 3) (x : Fin b) :
    (A.carriedLedger ip E).usage j x=mass (A.sampleBills ip)
      (fun s => if (E.block.placement s.read.guest).image s.original=x then s.increment j else 0) := by
  change bookAt E.block _ j x=_
  generalize A.sampleBills ip=K
  induction K with
  | nil => rfl
  | cons s tail ih =>
    simp only [bookAt,updated,mass,List.map_cons,List.sum_cons]
    rw [ih,Nat.add_comm]
    split <;> simp_all [eq_comm,mass]

theorem total_bookAt (B : State F) (L : List (Task F 21 3)) (j : Fin 3) :
    total (bookAt B L) j=mass L (fun s => s.increment j) := by
  induction L with
  | nil =>
    change mass (List.finRange b) (fun _ => 0)=0
    rw [mass_const,Nat.zero_mul]
  | cons x L ih =>
    rw [bookAt,total_updated,ih]
    simp [mass,Nat.add_comm]

theorem run_task_live {p r : Nat} {Q : SampleFactorial.PoolLayout b p} {mode : Mode b}
    {S E : Ledger F r} {L : List (Task F p r)} {xs : List (Fin b)}
    (run : Trace Q mode S L xs E) :
    ∀ s∈L,s.original∈E.block.live s.read.guest := by
  induction run with
  | done => simp
  | step S step L ok a _ E tail ih =>
    intro s sm
    rcases List.mem_cons.mp sm with same | hm
    · subst s
      exact (tail.keeps_original _ _
        ((one Q mode S step ok a).recorded.liveHere ▸ List.mem_cons_self)).1
    · exact ih s hm

private theorem sample_bills_native : A.Native ip (A.sampleBills ip) := by
  intro s sm
  obtain ⟨k,km,rfl⟩ := List.mem_map.mp sm
  obtain ⟨i,u,um,rfl⟩ := (A.task_iff k).mp km
  have full := A.prefix_core i u um
  exact ⟨i,u,(order_iff _ _ _ _).mpr full,rfl⟩

private theorem carry_distinct
    {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b} {S X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace Qs m S A.tasks st X)
    (later : Trace Qp m (A.carriedLedger ip X) L pt E) :
    ((A.sampleBills ip++L).map PrefixBills.id).Nodup := by
  rw [List.map_append]
  apply List.nodup_append.mpr
  have id_eq : (A.sampleBills ip).map PrefixBills.id=A.tasks.map PrefixBills.id := by
    unfold sampleBills
    rw [List.map_map]
    rfl
  rw [id_eq]
  refine ⟨PrefixBills.ids_nodup sample,PrefixBills.ids_nodup later,?_⟩
  intro x hx y hy eq
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,km,rfl⟩ := List.mem_map.mp hy
  have xLive := run_task_live sample s sm
  have no := later.no_seed_task k km
  let Seen (v : PrefixBills.OriginalId F) : Prop := v.2∈X.block.live v.1
  have p : Seen (PrefixBills.id s) := xLive
  exact no (Eq.mp (congrArg Seen eq) p)

/-- The full prefix, spanning the actual sample and the actual later
placements, has the same three budgets as one pass over the original
inventory. There is no bank reset and no double counting. -/
theorem carried_bills
    {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b} {S X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace Qs m S A.tasks st X)
    (later : Trace Qp m (A.carriedLedger ip X) L pt E) (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) :
    total E.usage 0≤2*b*T ∧
    (total E.usage 1:Rat)≤(b:Rat)*((101:Rat)/100*exactMean F) ∧
    (total E.usage 2:Rat)≤(b:Rat)*(4*exactMean F/(R:Rat)^4) := by
  have native : A.Native ip (A.sampleBills ip++L) := by
    intro s sm
    exact (List.mem_append.mp sm).elim (A.sample_bills_native ip s) (actual s)
  have charges := A.post_bills_of_ids ip (A.carry_distinct ip sample later)
    native t0 T0 r0 size upper core
  have full (j : Fin 3) : total E.usage j=mass (A.sampleBills ip++L) (fun s => s.increment j) := by
    rw [later.total_charge]
    change total (bookAt X.block _) j+_=_
    rw [total_bookAt]
    simp [mass,List.map_append,List.sum_append]
  simpa only [←full] using charges

/-- Running bad palette loss for the actual carried bank, with all
early bad children and tips retained at exactly their original host. -/
theorem carried_guard_loss
    {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b} {S X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace Qs m S A.tasks st X)
    (later : Trace Qp m (A.carriedLedger ip X) L pt E) (actual : A.Native ip L)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) (i : Fin b) (u : Fin (F i).order) :
    let step := A.postTask ip i u
    ((LoadCaps.guard E.usage step.active step.cap).length:Rat)≤(b:Rat)/1000000 := by
  obtain ⟨d,c,w⟩ := A.carried_bills ip sample later actual t0 T0 r0 size upper core
  exact A.post_guard_loss_of_bills ip E.usage t0 T0 r0 d c w i u

theorem native_trace_actual_charge
    {p r : Nat} {Q : SampleFactorial.PoolLayout b p} {mode : Mode b}
    {S E : Ledger F r} {L : List (Task F p r)} {xs : List (Fin b)}
    (run : Trace Q mode S L xs E) (j : Fin r) (x : Fin b) :
    E.usage j x=S.usage j x+mass L
      (fun task => if (E.block.placement task.read.guest).image task.original=x then task.increment j else 0) := by
  induction run with
  | done => simp [mass]
  | step S step L ok a xs E tail ih =>
    let mid := next Q mode S step ok a
    have placed : step.original∈mid.block.live step.read.guest :=
      (one Q mode S step ok a).recorded.liveHere ▸ List.mem_cons_self
    have addr : (E.block.placement step.read.guest).image step.original=a.val :=
      (tail.keeps_original _ _ placed).2.trans (one Q mode S step ok a).recorded.newImage
    rw [ih]
    change updated S.usage a.val step.increment j x+_ =_
    simp only [updated,mass,List.map_cons,List.sum_cons,addr,Nat.add_assoc]
    by_cases en : x=a.val
    · simp [en]
    · have rev : a.val≠x := fun h => en h.symm
      simp [en,rev]

/-- The bridge retains the already checked local bad-degree cap:
the degree row is exactly the old sample bank row at every host. -/
theorem carried_degree_same
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Q m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (x : Fin b) :
    (A.carriedLedger ip X).usage 0 x=X.usage 2 x := by
  rw [A.carried_charge ip,native_trace_actual_charge sample 2 x]
  change mass (A.sampleBills ip) _=0+_
  rw [Nat.zero_add]
  unfold sampleBills mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
  change (if (X.block.placement i).image u=x then (A.postTask ip i u).increment 0 else 0)=
    (if (X.block.placement i).image u=x then (A.task i u).increment 2 else 0)
  have c : (2:Fin 3)≠0 := by decide
  have d : (2:Fin 3)≠1 := by decide
  have value : (A.task i u).increment 2=(A.postTask ip i u).increment 0 := by
    change (sampleTask (exactMean F) T R (A.read i u) (A.root i) u (C.initial.live i)).increment 2=
      (A.postTask ip i u).increment 0
    cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u <;>
      simp [postTask,sampleTask,c,d,h,read]
  rw [value]

/-- Availability from the true carried bad bank after any accepted
later prefix, with the same physical degree/history hypotheses as
the original menu lemma. -/
theorem carried_running_ready
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (books : Fin 21→WeightBook b)
    {Qs : SampleFactorial.PoolLayout b 21} {S X E : Ledger F 3} {st pt : List (Fin b)}
    {L : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) S A.tasks st X)
    (later : Trace (postLayout b large mask) (.owners C.owners) (A.carriedLedger ip X) L pt E)
    (actual : A.Native ip L) (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R)
    (size : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) (startCore : S.block.LiveCore)
    (degree : ∀ x,E.block.used.degree x≤K R*T)
    (i : Fin b) (u : Fin (F i).order) (fresh : u∉E.block.live i)
    (history : (E.block.predecessorNames i u).length≤2001+2*R^2)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (sized : b≤22*cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let q := cellSize b (ip i u)
    let step := A.postTask ip i u
    let O := options (postLayout b large mask) (.owners C.owners) E step
    ready (postLayout b large mask) (.owners C.owners) E step ∧
      (95:Rat)/100*sigma*(q:Rat)≤(O.length:Rat) := by
  have live : X.block.LiveCore := sample.live_core startCore (fun s sm => by
    obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp sm
    exact (A.prefix_core j v vm).1)
  have loss := A.carried_guard_loss ip sample later actual t0 T0 (show 0<R by omega)
    size upper core i u
  exact A.post_running_ready_from_guard ip large mask books later actual big core live degree
    i u loss fresh history micro sized err check small

/-- The original sample degree guard already proves the local carry
bound for degree. The corresponding pre-handover local child/tip
caps require checking those guards during the sample itself. -/
theorem carried_degree_cap
    {Q : SampleFactorial.PoolLayout b 21} {m : Mode b} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Q m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (t0 : 0<exactMean F) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (x : Fin b) :
    (A.carriedLedger ip X).usage 0 x≤10000001*T := by
  have native (s : Task F 21 3) (sm : s∈A.tasks) : SampleBankRule (exactMean F) T R s := by
    obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
    have hc := (A.prefix_core i u um).1
    have cnt := (F i).core_edge_count hc
    have c := core i
    have d : (F i).coreGraph.degree u≤T := Nat.le_trans (List.length_filter_le _ _) (by omega)
    have w := tip i u hc
    have small := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt t0)
    apply sampleTask_rule (exactMean F) t0 T R T0 (A.read i u) (A.root i) u _ d
    change (tipCount (F i) u:Rat)≤exactMean F/1000
    grind
  have caps := SampleBank.actual_guard_cap sample _ (Rat.le_of_lt t0) T R native
    (samplePressure_start _ (Rat.le_of_lt t0) T R) x
  rw [A.carried_degree_same ip sample]
  exact caps.2.1

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
