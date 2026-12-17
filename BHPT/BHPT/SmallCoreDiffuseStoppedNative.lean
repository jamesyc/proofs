module
public import BHPT.SmallCoreDiffusePostSchedule

@[expose] public section

/-! The stopped process is the actual hybrid walk on the original
post-sample task list. Stick to its policy and carry the invariant
at each entered row and at the final live state. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.Walk
open SafePairs
open Chronology (Ledger Task ready next)
variable {F : Family b} {p r : Nat} {P : SampleFactorial.PoolLayout b p} {m : Mode b}
variable {a : Fin b} {stop : Ledger F r→Bool} {policy : Policy P m F r}

structure Certified (I : Ledger F r→List (Task F p r)→Prop) (S : Ledger F r) (L : List (Task F p r)) where
  run : Run b L.length
  walk : Walk P m a stop policy S L run
  endpoint : ∀ word,run.Reached word→∃ K,
    L=(walk.entered word).map (fun v => v.base.task)++K ∧
    I (walk.realized word) K ∧ (K=[] ∨ stop (walk.realized word)=true)
  entered_at : ∀ word,run.Reached word→∀ v∈walk.entered word,∃ K,
    I v.base.before (v.base.task::K) ∧ stop v.base.before=false

noncomputable def buildCertified (I : Ledger F r→List (Task F p r)→Prop)
    (available : ∀ S t T,I S (t::T)→stop S=false→ready P m S t)
    (kept : ∀ S t T (ok : ready P m S t),I S (t::T)→stop S=false→
      ∀ x : {x // x∈(policy S t ok).labels},
        I (next P m S t ok ((policy S t ok).lift x)) T) :
    (S : Ledger F r)→(L : List (Task F p r))→I S L→
      Certified (P:=P) (m:=m) (a:=a) (stop:=stop) (policy:=policy) I S L
  | S,[],h => ⟨.finish,.finish S,fun _ _ => ⟨[],rfl,h,.inl rfl⟩,by simp [entered]⟩
  | S,t::T,h => by
    by_cases halted : stop S=true
    · exact ⟨.frozen a (t::T).length,.frozen S (t::T) halted,
        fun _ _ => ⟨t::T,rfl,h,.inr halted⟩,by simp [entered]⟩
    · have alive : stop S=false := Bool.eq_false_iff.mpr halted
      let ok := available S t T h alive
      let row := policy S t ok
      let branch (x : {x // x∈row.labels}) := buildCertified I available kept
        (next P m S t ok (row.lift x)) T (kept S t T ok h alive x)
      let run := Run.draw row.labels row.nodup row.law (fun x => (branch x).run)
      let walk : Walk P m a stop policy S (t::T) run :=
        .move S t T alive ok row rfl _ (fun x => (branch x).walk)
      refine ⟨run,walk,?_,?_⟩
      · intro word reached
        dsimp only [run] at reached
        cases reached with
        | @step _ _ _ _ _ x tr goes =>
          obtain ⟨K,eq,last,stop⟩ := (branch x).endpoint tr goes
          exact ⟨K,by simp only [walk,entered,dite_eq_left x.property,List.map_cons,List.cons_append]; rw [←eq],
            by simpa only [walk,realized,dite_eq_left x.property] using last,
            by simpa only [walk,realized,dite_eq_left x.property] using stop⟩
      · intro word reached
        dsimp only [run] at reached
        cases reached with
        | @step _ _ _ _ _ x tr goes =>
          simp only [walk,entered,dite_eq_left x.property,List.mem_cons]
          intro v vm
          rcases vm with rfl | later
          · exact ⟨T,h,alive⟩
          · exact (branch x).entered_at tr goes v later

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.Walk

namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def ordinaryFlag (s : Task F 21 3) : Bool :=
  decide (s.original∈A.ordinarySites s.read.guest)

noncomputable def seenTasks (E : Ledger F 3) : List (Task F 21 3) :=
  (A.postTasks ip).filter (fun s => decide (s.original∈E.block.live s.read.guest))

theorem seenTasks_eq
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {W V : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : Trace Qp (.owners C.owners) (A.carriedLedger ip X) W pt E)
    (split : A.postTasks ip=W++V) :
    A.seenTasks ip E=W := by
  unfold seenTasks
  rw [split,List.filter_append]
  have w : W.filter (fun s => decide (s.original∈E.block.live s.read.guest))=W :=
    List.filter_eq_self.mpr (fun s sm => decide_eq_true (run_task_live run s sm))
  rw [w]
  have v : V.filter (fun s => decide (s.original∈E.block.live s.read.guest))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro s sm
    have si : s∈A.postTasks ip := split ▸ List.mem_append_right _ sm
    obtain ⟨i,u,um,rfl⟩ := (A.post_task_iff ip s).mp si
    obtain ⟨ord,unsampled⟩ := (A.later_site i u).mp um
    have not_seed := (order_iff _ _ _ _).mp ord |>.2
    have absent : u∉X.block.live i := by
      intro present
      obtain ⟨v,vm,eq,pay⟩ := sample.new_original_has_task i u present not_seed
      obtain ⟨j,z,zm,rfl⟩ := (A.task_iff v).mp vm
      change j=i at eq
      subst j
      exact unsampled (pay ▸ zm)
    rw [decide_eq_true_eq]
    intro present
    obtain ⟨v,vm,eq,pay⟩ := run.new_original_has_task i u present absent
    have same : PrefixBills.id v=PrefixBills.id (A.postTask ip i u) := by
      cases eq
      exact congrArg (Sigma.mk v.read.guest) pay
    have nodup := A.post_ids ip
    rw [split,List.map_append,List.nodup_append] at nodup
    exact nodup.2.2 _ (List.mem_map.mpr ⟨v,vm,rfl⟩) _ (List.mem_map.mpr ⟨_,sm,rfl⟩) same
  rw [v,List.append_nil]

noncomputable def nativeStop (tiny : Bool) (E : Ledger F 3) : Bool :=
  tiny && decide (∃ x,(4:Rat)*exactMean F<(A.goodBook E (A.seenTasks ip E) A.ordinaryFlag x:Rat))

noncomputable def nativeKind (tiny : Bool) (s : Task F 21 3) : ChoiceKind :=
  if A.goodFlagNative s then
    if tiny && A.ordinaryFlag s then .proportional else .least
  else .exceptional

noncomputable def nativeAdjustment (X : Ledger F 3) (s : Task F 21 3) (x : Fin b) : Rat :=
  if A.ordinaryFlag s then ordinaryBase X A.tasks (label x) (localIndex x) else 0

noncomputable def nativePrice (X E : Ledger F 3) (s : Task F 21 3) (x : Fin b) : Rat :=
  (A.goodBook E (A.seenTasks ip E) (fun z => A.ordinaryFlag z==A.ordinaryFlag s) x:Rat)+
    A.nativeAdjustment X s x

def PolicyInvariant (P : SampleFactorial.PoolLayout b 21) (X : Ledger F 3) (tiny : Bool)
    (E : Ledger F 3) (rest : List (Task F 21 3)) : Prop :=
  ∃ done word,A.postTasks ip=done++rest ∧
    A.GuardedGoodPrefix P (.owners C.owners) (A.carriedLedger ip X) A.ordinaryFlag tiny done word E


private theorem ordinary_stop_alive (tiny : Bool) {E : Ledger F 3}
    {W : List (Task F 21 3)} (seen : A.seenTasks ip E=W)
    (on : tiny=true) (alive : A.nativeStop ip tiny E=false) :
    ∀ x,(A.goodBook E W A.ordinaryFlag x:Rat)≤4*exactMean F := by
  intro x
  by_cases h : (A.goodBook E W A.ordinaryFlag x:Rat)≤4*exactMean F
  · exact h
  · have over := Rat.not_le.mp h
    have has : ∃ x,(4:Rat)*exactMean F<(A.goodBook E W A.ordinaryFlag x:Rat) := ⟨x,over⟩
    simp [nativeStop,on,seen,has] at alive

private theorem adj_range {Qs : SampleFactorial.PoolLayout b 21} {X : Ledger F 3}
    {st : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (shape : Qs.poolOf=label) (large : 462≤b)
    (t0 : 0<exactMean F) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (s : Task F 21 3) (x : Fin b) :
    -exactMean F≤A.nativeAdjustment X s x ∧ A.nativeAdjustment X s x≤exactMean F := by
  have cap := (A.actual_compensation sample shape large t0 T0 ρtiny core tip (label x)).2 (localIndex x)
  have pos := Rat.le_of_lt t0
  unfold nativeAdjustment
  split <;> grind

/-- A complete literal mixed policy compilation on the native
schedule. Each move is either the measured proportional row, the
actual compensated minimum, or a legal bad singleton. The invariant
is earned at every entered row and at any completed or stopped
endpoint; no no-stop probability estimate is assumed. -/
noncomputable def compile_native_walk
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (books : Fin 21→WeightBook b)
    {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (tiny : Bool) (dummy : Fin b)
    (stock : ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean ip j)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (err : Fin 21→Rat)
    (check : ∀ j,(CyclicCells.pool b large books j).Checked sigma (err j) mask)
    (small : ∀ j,err j≤(1:Rat)/200*sigma*(cellSize b j:Rat)) :
    let P := postLayout b large mask
    let V := A.measuredOrdinaryTilt sample rfl large t0 T0 ρtiny core tip (A.ordinaryMean ip) stock
    let policy := choosePolicy P (.owners C.owners) (A.nativeKind tiny) V.weight V.positive (A.nativePrice ip X)
    Walk.Certified (P:=P) (m:=.owners C.owners) (a:=dummy) (stop:=A.nativeStop ip tiny)
      (policy:=policy) (A.PolicyInvariant ip P X tiny) (A.carriedLedger ip X) (A.postTasks ip) := by
  let P := postLayout b large mask
  let m := Mode.owners C.owners
  let V := A.measuredOrdinaryTilt sample rfl large t0 T0 ρtiny core tip (A.ordinaryMean ip) stock
  let policy := choosePolicy P m (A.nativeKind tiny) V.weight V.positive (A.nativePrice ip X)
  let I := A.PolicyInvariant ip P X tiny
  have readyNow (E : Ledger F 3) (s : Task F 21 3) (rest : List (Task F 21 3)) (inv : I E (s::rest)) :
      ready P m E s ∧ (95:Rat)/100*sigma*(P.poolSize s.read.pool:Rat)≤(options P m E s).length := by
    obtain ⟨W,hist,split,guarded⟩ := inv
    have mem : s∈A.postTasks ip := split ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨i,u,um,rfl⟩ := (A.post_task_iff ip s).mp mem
    have paid := A.scheduled_guarded_next ip large mask books sample guarded i u split t0 T0 big ρtiny
      sizes upper core tip initialBad (micro _) (err _) (check _) (small _)
    have sz : P.poolSize (A.postTask ip i u).read.pool=cellSize b (ip i u) := post_pool_exact large mask _
    rw [sz]
    exact ⟨paid.1,paid.2.1⟩
  have add (E : Ledger F 3) (s : Task F 21 3) (rest : List (Task F 21 3)) (ok : ready P m E s)
      (inv : I E (s::rest)) (alive : A.nativeStop ip tiny E=false)
      (x : {x // x∈(policy E s ok).labels}) :
      I (next P m E s ok ((policy E s ok).lift x)) rest := by
    obtain ⟨W,hist,split,guarded⟩ := inv
    have actual := A.actual_post_prefix ip (fun _ sm => split ▸ List.mem_append_left _ sm)
    have tr := (A.guarded_good_prefix_caps ip guarded actual sizes upper tip t0 (by omega)
      (Rat.le_trans ρtiny (by decide +kernel))).1
    have seen := A.seenTasks_eq ip sample tr split
    have bound := (readyNow E s rest ⟨W,hist,split,guarded⟩).2
    have chosen : A.GoodChoice E W A.ordinaryFlag tiny s (options P m E s) (P.poolSize s.read.pool) x.val := by
      intro goodRow
      by_cases h : (tiny && A.ordinaryFlag s)=true
      · have t := (Bool.and_eq_true_iff.mp h).1
        simp only [h, ↓reduceIte]
        exact A.ordinary_stop_alive ip tiny seen t alive
      · rw [ite_eq_right h]
        refine ⟨options_nodup _ _ _ _,bound,?_,A.nativeAdjustment X s,
          fun y => (A.adj_range sample rfl large t0 T0 ρtiny core tip s y).1,
          fun y => (A.adj_range sample rfl large t0 T0 ρtiny core tip s y).2,?_⟩
        · rw [post_pool_exact]
          exact cell_balanced b large _
        · have label : x.val∈(Row.least ok (A.nativePrice ip X E s)).labels := by
            simpa [policy,choosePolicy,nativeKind,goodRow,h] using x.property
          have min := Row.least_balanced ok (A.nativePrice ip X E s) x.val label
          simpa only [nativePrice,seen] using min
    refine ⟨W++[s],hist++[x.val],?_,?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using split
    · exact guarded.place s ok ((policy E s ok).lift x) chosen
  exact Walk.buildCertified I (fun E s rest inv _ => (readyNow E s rest inv).1) add
    (A.carriedLedger ip X) (A.postTasks ip) ⟨[],[],rfl,.start⟩


/-- Paid prefixes exclude all frozen dummy draws. If the endpoint
is not stopped then every original core vertex has been placed. -/
theorem native_endpoint
    {Qs P : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {tiny : Bool} {dummy : Fin b} {policy : Policy P (.owners C.owners) F 3}
    (D : Walk.Certified (P:=P) (m:=.owners C.owners) (a:=dummy) (stop:=A.nativeStop ip tiny)
      (policy:=policy) (A.PolicyInvariant ip P X tiny) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word)
    (t0 : 0<exactMean F) (b0 : 0<b) (ρsmall : ρ≤(1:Rat)/2)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    let E := D.walk.realized word
    let paid := (D.walk.entered word).map (fun v => v.base.task)
    ∃ left hist, A.postTasks ip=paid++left ∧
      Trace P (.owners C.owners) (A.carriedLedger ip X) paid hist E ∧
      (left=[] ∨ tiny=true ∧ ∃ x,(4:Rat)*exactMean F<(A.goodBook E paid A.ordinaryFlag x:Rat)) ∧
      (A.nativeStop ip tiny E=false→∀ i,(E.block.live i).Perm (F i).coreLabels) := by
  let E := D.walk.realized word
  let paid := (D.walk.entered word).map (fun v => v.base.task)
  obtain ⟨left,split,inv,closed⟩ := D.endpoint word reach
  obtain ⟨W,hist,orig,run⟩ := inv
  have w : W=paid := List.append_cancel_right (orig.symm.trans split)
  subst W
  have act := A.actual_post_prefix ip (fun s (sm : s∈paid) => split ▸ List.mem_append_left _ sm)
  have trace := (A.guarded_good_prefix_caps ip run act sizes upper tip t0 b0 ρsmall).1
  have seen := A.seenTasks_eq ip sample trace split
  refine ⟨left,hist,split,trace,?_,?_⟩
  · rcases closed with empty | halted
    · exact .inl empty
    · right
      simpa [nativeStop,seen] using halted
  · intro notStopped i
    have empty := closed.resolve_right (by rw [notStopped]; decide)
    have full : A.postTasks ip=paid := by simpa [empty] using split
    rw [←full] at trace
    exact A.post_schedule_covers_core ip sample trace i

/-- Exact mean of the compiled law actually used on an entered
proportional row. Use the existing score/compensator apparatus to
sum these over a reached word; frozen and other rows are zero for
the masked ordinary score. -/
theorem native_entered_named
    {P : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {tiny : Bool}
    (H : TiltFamily b)
    (v : Entered (choosePolicy P (.owners C.owners) (A.nativeKind tiny) H.weight H.positive
      (A.nativePrice ip X)))
    (hTiny : tiny=true) (hOrd : A.ordinaryFlag v.base.task=true) (x : Fin b) :
    v.forecast (fun _ s y => if y=x then (tipCount (F s.read.guest) s.original:Rat) else 0)=
      if x∈options P (.owners C.owners) v.base.before v.base.task then
        (tipCount (F v.base.task.read.guest) v.base.task.original:Rat)*H.weight x/
          rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight else 0 := by
  have hg : A.goodFlagNative v.base.task=true := by
    have ord : v.base.task.original∈A.ordinarySites v.base.task.read.guest := of_decide_eq_true hOrd
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).2
  have k : A.nativeKind tiny v.base.task=.proportional := by simp [nativeKind,hTiny,hOrd,hg]
  exact v.actual_weighted k (fun _ s => (tipCount (F s.read.guest) s.original:Rat)) x

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
