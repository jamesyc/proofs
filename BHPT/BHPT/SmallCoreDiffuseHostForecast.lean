module
public import BHPT.SmallCoreDiffusePairForecast
public import BHPT.SmallCoreTinyNativeJoin

@[expose] public section

/-! The whole actual entered host forecast is bounded around its
sample-compensated target, with literal grouped column weights. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def ordinaryHostRead (x : Fin b) (_ : Ledger F 3) (s : Task F 21 3) (z : Fin b) : Rat :=
  if z=x then A.normalizedOrdinary s else 0

noncomputable def ordinaryCellMean (j : Fin 21) : Rat :=
  A.ordinaryMean ip j/exactMean F

theorem ordinary_cell_mean_exact (t0 : 0<exactMean F)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (j : Fin 21) :
    totalWeight (A.pairBook ip t0 sizes upper j) 0/(cellSize b j:Rat)=A.ordinaryCellMean ip j := by
  let cell (i : Fin b) := rowMass (A.ordinarySites i) (fun u => if ip i u=j then (tipCount (F i) u:Rat) else 0)
  have eq (i : Fin b) : A.ordinaryCell ip j i=(exactMean F)⁻¹*cell i := by
    unfold ordinaryCell cell
    rw [←rowMass_scale]
    apply rowMass_congr
    intro u _
    by_cases h : ip i u=j <;> simp [h,Rat.div_def,Rat.mul_comm]
  change rowMass (List.finRange b) (A.ordinaryCell ip j)/(cellSize b j:Rat)=_
  rw [rowMass_congr _ _ _ (fun i _ => eq i),rowMass_scale]
  unfold ordinaryCellMean ordinaryMean w
  change (exactMean F)⁻¹*rowMass (List.finRange b) cell/(cellSize b j:Rat)=
    rowMass (List.finRange b) cell/(cellSize b j:Rat)/exactMean F
  simp only [Rat.div_def]
  grind

noncomputable def maskedTerm (P : SampleFactorial.PoolLayout b 21) (x : Fin b)
    (s : Task F 21 3) : Rat :=
  if P.allows s.read.guest s.read.pool x then
    A.normalizedOrdinary s/poolMass (P:=P) x else 0

noncomputable def outlierTerm (P : SampleFactorial.PoolLayout b 21) (x : Fin b)
    (flag : Fin b→Bool) (s : Task F 21 3) : Rat :=
  if flag s.read.guest then 0 else A.maskedTerm P x s

theorem maskedTerm_nonneg (t0 : 0<exactMean F)
    (P : SampleFactorial.PoolLayout b 21) (x : Fin b) (s : Task F 21 3) :
    0≤A.maskedTerm P x s := by
  unfold maskedTerm
  split
  · exact Rat.mul_nonneg (A.normalized_ordinary_nonneg t0 s)
      (Rat.le_of_lt (Rat.inv_pos.mpr (poolMass_pos (P:=P) x)))
  · decide

theorem actual_single_group
    (P : SampleFactorial.PoolLayout b 21) (x : Fin b) (flag : Fin b→Rat) :
    rowMass (A.postTasks ip) (fun s => A.maskedTerm P x s*flag s.read.guest)=
      rowMass (List.finRange b) (fun i => A.ordinaryCell ip (P.poolOf x) i*
        (bit P.mask i x*flag i))/poolMass (P:=P) x := by
  rw [←A.ordinary_fold ip (P.poolOf x) (fun i => bit P.mask i x*flag i),
    Rat.div_def,Rat.mul_comm _ (poolMass (P:=P) x)⁻¹,←rowMass_scale]
  apply rowMass_congr
  intro s _
  unfold maskedTerm SampleFactorial.PoolLayout.allows
  by_cases pool : s.read.pool=P.poolOf x
  · rw [ite_eq_left pool,decide_eq_true pool.symm]
    cases h : P.mask s.read.guest x
    · simp [h,bit,Rat.mul_zero,Rat.zero_mul]
    · simp only [h,bit,Bool.true_and,↓reduceIte,Rat.one_mul,Rat.div_def]
      grind
  · have inv : P.poolOf x≠s.read.pool := fun a => pool a.symm
    rw [ite_eq_right pool,decide_eq_false inv]
    simp [Rat.mul_zero,Rat.zero_mul]

private theorem actual_masked_stock (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (t0 : 0<exactMean F) (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (x : Fin b) (ε err : Rat)
    (check : (CyclicCells.pool b large (A.pairBook ip t0 sizes upper) (label x)).Checked sigma err mask)
    (small : err≤ε*(cellSize b (label x):Rat)) :
    rowMass (A.postTasks ip) (A.maskedTerm (postLayout b large mask) x)≤
      A.ordinaryCellMean ip (label x)/1000+ε := by
  let P := postLayout b large mask
  let j := label x
  let q := (cellSize b j:Rat)
  have q0 : 0<q := Rat.natCast_pos.mpr (cell_pos b large j)
  have stock := A.actual_single_group ip P x (fun _ => 1)
  simp only [Rat.mul_one] at stock
  change rowMass (A.postTasks ip) (A.maskedTerm P x)=
    columnWeight (A.pairBook ip t0 sizes upper j) mask 0 x/poolMass (P:=P) x at stock
  have e : poolMass (P:=P) x=q := by unfold poolMass; rw [post_pool_exact]; rfl
  rw [stock,e]
  apply Rat.le_of_mul_le_mul_right _ q0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  have col := (check.reads 0 x).2
  change columnWeight (A.pairBook ip t0 sizes upper j) mask 0 x≤
    sigma*totalWeight (A.pairBook ip t0 sizes upper j) 0+err at col
  have eq := A.ordinary_cell_mean_exact ip t0 sizes upper j
  have eq2 : A.ordinaryCellMean ip j*q=totalWeight (A.pairBook ip t0 sizes upper j) 0 := by
    rw [←eq,Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  change err≤ε*q at small
  unfold sigma at col
  grind

theorem actual_bad_stock (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (t0 : 0<exactMean F) (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (x : Fin b) (flag : Fin b→Bool) (ε : Rat) (eps0 : 0≤ε)
    (few : (((List.finRange b).filter (fun i => !flag i)).length:Rat)≤4*ε*(cellSize b (label x):Rat)) :
    rowMass (A.postTasks ip) (A.outlierTerm (postLayout b large mask) x flag)≤5*ε := by
  let P := postLayout b large mask
  let j := label x
  let q := (cellSize b j:Rat)
  let K := List.finRange b
  let f (i : Fin b) := if flag i then (0:Rat) else 1
  have q0 : 0<q := Rat.natCast_pos.mpr (cell_pos b large j)
  have e : poolMass (P:=P) x=q := by unfold poolMass; rw [post_pool_exact]; rfl
  have form := A.actual_single_group ip P x f
  change _=rowMass K (fun i => A.ordinaryCell ip j i*(bit mask i x*f i))/poolMass (P:=P) x at form
  have outer : rowMass (A.postTasks ip) (A.outlierTerm P x flag)=
      rowMass K (fun i => A.ordinaryCell ip j i*(bit mask i x*f i))/q := by
    rw [←e,←form]
    apply rowMass_congr
    intro s _
    cases h : flag s.read.guest <;> simp [outlierTerm,f,h,Rat.mul_zero,Rat.mul_one]
  rw [outer]
  apply Rat.le_of_mul_le_mul_right _ q0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
  have sub := rowMass_le K (fun i => A.ordinaryCell ip j i*(bit mask i x*f i))
    (fun i => if !flag i then (101:Rat)/100 else 0) (fun i _ => by
    have bound := A.ordinaryCell_cap ip t0 j i (sizes i) (upper i)
    cases hg : flag i <;> cases hm : mask i x <;>
      simp [f,bit,hg,hm,Rat.mul_zero,Rat.mul_one,bound] <;> decide +kernel)
  rw [←rowMass_filter,rowMass_const] at sub
  have lim := Rat.mul_le_mul_of_nonneg_left few (by decide +kernel : (0:Rat)≤101/100)
  have non := Rat.mul_nonneg eps0 (Rat.le_of_lt q0)
  grind


abbrev HostVisit (P : SampleFactorial.PoolLayout b 21) (H : TiltFamily b) (X : Ledger F 3) :=
  Entered (choosePolicy P (.owners C.owners) (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))

noncomputable def hostReads (P : SampleFactorial.PoolLayout b 21) (H : TiltFamily b)
    (X : Ledger F 3) (t0 : 0<exactMean F) (x : Fin b) (flag : Fin b→Bool) :
    TinyMeans.Reads (A.HostVisit ip P H X) where
  mass v := A.normalizedOrdinary v.base.task/poolMass (P:=P) x
  mass0 v := Rat.mul_nonneg (A.normalized_ordinary_nonneg t0 v.base.task)
    (Rat.le_of_lt (Rat.inv_pos.mpr (poolMass_pos (P:=P) x)))
  inMask v := P.allows v.base.task.read.guest v.base.task.read.pool x
  offered v := decide (x∈options P (.owners C.owners) v.base.before v.base.task)
  goodRow v := flag v.base.task.read.guest
  secondMask _ := true
  denominator v :=
    if P.poolOf x=v.base.task.read.pool ∧ A.ordinaryFlag v.base.task=true then
      max ((95:Rat)/100000)
        (rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight/poolMass (P:=P) x)
    else sigma
  withinMask v h := option_in_mask P (.owners C.owners) v.base.before v.base.task x (of_decide_eq_true h)
  denomLow v := by
    split
    · rw [Rat.max_def]; split <;> grind
    · decide +kernel

theorem hostReads_exact (P : SampleFactorial.PoolLayout b 21) (H : TiltFamily b)
    (X : Ledger F 3) (t0 : 0<exactMean F) (x : Fin b) (flag : Fin b→Bool)
    (v : A.HostVisit ip P H X)
    (paid : P.poolOf x=v.base.task.read.pool→A.ordinaryFlag v.base.task=true→
      (95:Rat)/100000*poolMass (P:=P) x≤
        rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight) :
    (A.hostReads ip P H X t0 x flag).mean (H.weight x) v=v.forecast (A.ordinaryHostRead x) := by
  let task := v.base.task
  let O := options P (.owners C.owners) v.base.before task
  by_cases ord : A.ordinaryFlag task=true
  · have native : task.original∈A.ordinarySites task.read.guest := of_decide_eq_true ord
    have g : A.goodFlagNative task=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp native).2).2
    have kind : A.nativeKind true task=.proportional := by simp [nativeKind,g,ord]
    change _=v.forecast (fun _ s z => if z=x then A.normalizedOrdinary s else 0)
    rw [v.actual_weighted kind]
    by_cases offer : x∈O
    · have selected := option_in_mask P (.owners C.owners) v.base.before task x offer
      have same : P.poolOf x=task.read.pool := of_decide_eq_true (Bool.and_eq_true_iff.mp selected).1
      have q0 := poolMass_pos (P:=P) x
      have d : (95:Rat)/100000≤rowMass O H.weight/poolMass (P:=P) x := by
        apply Rat.le_of_mul_le_mul_right _ q0
        rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
        exact paid same ord
      change (if decide (x∈O) then A.normalizedOrdinary task/poolMass (P:=P) x*H.weight x/
        (if P.poolOf x=task.read.pool ∧ A.ordinaryFlag task=true then
          max ((95:Rat)/100000) (rowMass O H.weight/poolMass (P:=P) x) else sigma) else 0)=
        (if x∈O then _ else 0)
      rw [ite_eq_left (decide_eq_true offer),ite_eq_left offer,ite_eq_left ⟨same,ord⟩,Rat.max_def,ite_eq_left d]
      exact normalized_ratio _ _ _ _ q0
    · change (if decide (x∈O) then _ else 0)=(if x∈O then _ else 0)
      simp [offer]
  · have z : A.normalizedOrdinary task=0 := by simp [normalizedOrdinary,ord]
    rw [v.forecast_zero (A.ordinaryHostRead x) (fun y => by
      change (if y=x then A.normalizedOrdinary task else 0)=0
      simp [z])]
    change (if decide (x∈O) then A.normalizedOrdinary task/poolMass (P:=P) x*H.weight x/_ else 0)=0
    simp [z,Rat.div_def,Rat.zero_mul]

private theorem hostReads_good (P : SampleFactorial.PoolLayout b 21) (H : TiltFamily b)
    (X : Ledger F 3) (t0 : 0<exactMean F) (x : Fin b) (flag : Fin b→Bool) (e : Rat)
    (e0 : 0≤e) (v : A.HostVisit ip P H X)
    (paid : P.poolOf x=v.base.task.read.pool→A.ordinaryFlag v.base.task=true→
      flag v.base.task.read.guest=true→
      (sigma-2*e)*poolMass (P:=P) x≤
        rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight)
    (good : flag v.base.task.read.guest=true) :
    (1:Rat)/1000-2*e≤(A.hostReads ip P H X t0 x flag).denominator v := by
  change _≤if P.poolOf x=v.base.task.read.pool ∧ A.ordinaryFlag v.base.task=true then
      max ((95:Rat)/100000)
        (rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight/poolMass (P:=P) x)
    else sigma
  split
  · rename_i h
    have q0 := poolMass_pos (P:=P) x
    have z : sigma-2*e≤rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight/poolMass (P:=P) x := by
      apply Rat.le_of_mul_le_mul_right _ q0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
      exact paid h.1 h.2 good
    rw [Rat.max_def]
    unfold sigma at z
    split <;> grind
  · unfold sigma
    grind

/-- Full single-host compensator, centered at the compensated target.
The estimate is simultaneous over all reached words and all hosts. -/
theorem compiled_native_host_upper
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (d : Nat) (d0 : 0<d)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked
      sigma (slack (cellSize b j) d) mask)
    (small : ∀ j,slack (cellSize b j) d≤outlierScale R*(cellSize b j:Rat))
    (room : ∀ j,(44:Rat)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R)*(cellSize b j:Rat))
    (acc : 2904*((d:Rat)⁻¹)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R))
    (mean : ∀ j,A.ordinaryMean ip j≤(11:Rat)/10*exactMean F)
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word) (x : Fin b) :
    rowMass (D.walk.entered word) (fun v => v.forecast (A.ordinaryHostRead x))≤
      H.weight x*A.ordinaryCellMean ip (label x)+12500*outlierScale R := by
  let P := postLayout b large mask
  let books := A.pairBook ip t0 sizes upper
  let ε := outlierScale R
  let flag := H.goodFlag large books mask ε (label x)
  let req := A.hostReads ip P H X t0 x flag
  have εp := outlierScale_pos R big
  have εs := outlierScale_small R big
  have err j : slack (cellSize b j) d≤((1:Rat)/10^8)*(cellSize b j:Rat) :=
    Rat.le_trans (small j) (Rat.mul_le_mul_of_nonneg_right εs Rat.natCast_nonneg)
  have paid (v : A.HostVisit ip P H X) (vm : v∈D.walk.entered word)
      (cell : P.poolOf x=v.base.task.read.pool) (ordinary : A.ordinaryFlag v.base.task=true) :=
    A.compiled_entered_plate ip large mask sample dummy H t0 T0 big ρtiny sizes upper core tip
      initialBad micro (fun j => slack (cellSize b j) d) check err D word reach x v vm cell ordinary
  have exact (v : A.HostVisit ip P H X) (vm : v∈D.walk.entered word) :
      req.mean (H.weight x) v=v.forecast (A.ordinaryHostRead x) :=
    A.hostReads_exact ip P H X t0 x flag v (fun cell ordinary => by
      simpa only [show (95:Rat)/100*sigma=(95:Rat)/100000 by decide +kernel] using
        (paid v vm cell ordinary).1)
  have good (v : A.HostVisit ip P H X) (vm : v∈D.walk.entered word) (fg : req.goodRow v=true) :
      (1:Rat)/1000-2*ε≤req.denominator v :=
    A.hostReads_good ip P H X t0 x flag ε (Rat.le_of_lt εp) v
      (fun cell ordinary ht => ((paid v vm cell ordinary).2 ht).1) fg
  have masked := A.actual_masked_stock ip large mask t0 sizes upper x ε _ (check _) (small _)
  have out := H.badFlag_count large books mask ε εp (label x) d0 (check _) (room _) acc
  have bad := A.actual_bad_stock ip large mask t0 sizes upper x flag ε (Rat.le_of_lt εp) out
  have maskP := Rat.le_trans (D.walk.entered_task_upper word reach (A.maskedTerm P x)
    (fun s _ => A.maskedTerm_nonneg t0 P x s)) masked
  have badP := Rat.le_trans (D.walk.entered_task_upper word reach (A.outlierTerm P x flag)
    (fun s _ => by unfold outlierTerm; split; decide; exact A.maskedTerm_nonneg t0 P x s)) bad
  have mu : A.ordinaryCellMean ip (label x)≤(11:Rat)/10 := by
    unfold ordinaryCellMean
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
    exact mean _
  rw [rowMass_congr _ _ _ (fun v vm => (exact v vm).symm)]
  exact req.upper_list _ ε _ _ (Rat.le_of_lt εp) εs mu (Rat.le_of_lt (H.positive x))
    (H.weight_band x).2 good maskP badP


open Nibble

theorem ordinary_host_read_bound (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (x : Fin b)
    (E : Ledger F 3) (s : Task F 21 3) (y : Fin b) :
    0≤A.ordinaryHostRead x E s y ∧ A.ordinaryHostRead x E s y≤B := by
  unfold ordinaryHostRead
  split
  · refine ⟨A.normalized_ordinary_nonneg t0 s,?_⟩
    unfold normalizedOrdinary
    split
    · rename_i good
      have ord : s.original∈A.ordinarySites s.read.guest := of_decide_eq_true good
      have raw := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).1).2.2
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr raw)
        (Rat.le_of_lt (Rat.inv_pos.mpr t0))) fit
    · exact B0
  · exact ⟨Rat.le_refl,B0⟩

noncomputable def nativeHostTest (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (x : Fin b) : Weighted.Test F 21 3 B :=
  ⟨A.ordinaryHostRead x,A.ordinary_host_read_bound t0 B B0 fit x,false⟩

/-- On the compiled walk, the uncentered score is exactly the true
physical load book divided by the mean. This includes the crossing
move, but never any zero-valued frozen padding. -/
theorem host_score_is_physical
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {dummy : Fin b}
    {stop : Ledger F 3→Bool} {policy : Policy P mode F 3}
    {S : Ledger F 3} {L : List (Task F 21 3)} {Q : Weighted.Run b L.length}
    (D : Walk P mode dummy stop policy S L Q) (word : List (Fin b)) (reach : Q.Reached word)
    (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B) (x : Fin b) :
    (D.score B0 (A.ordinaryHostRead x) (A.ordinary_host_read_bound t0 B B0 fit x)).rawTotal word=
      (A.goodBook (D.realized word) ((D.entered word).map (fun v => v.base.task)) A.ordinaryFlag x:Rat)/exactMean F := by
  induction D generalizing word with
  | finish => cases reach; simp [Score.rawTotal,Walk.score,Walk.entered,goodBook,mass,Rat.div_def,Rat.zero_mul]
  | frozen S L halted =>
    rw [show (Walk.frozen S L halted |>.score B0 (A.ordinaryHostRead x)
        (A.ordinary_host_read_bound t0 B B0 fit x))=Score.zeros B0 (Run.frozen dummy L.length) by rfl,
      Score.zeros_raw B0 _ _ reach]
    simp [Walk.entered,goodBook,mass,Rat.div_def,Rat.zero_mul]
  | move S s L alive ok row sound children rest ih =>
    cases reach with
    | @step _ _ _ _ _ a tr goes =>
      let moved := (next P mode S s ok (row.lift a))
      let endS := (rest a).realized tr
      let record := (one P mode S s ok (row.lift a)).recorded
      have hLive : s.original∈moved.block.live s.read.guest :=
        record.liveHere ▸ List.mem_cons_self
      have address : (endS.block.placement s.read.guest).image s.original=a.val :=
        ((rest a).keeps_original tr goes _ _ hLive).2.trans record.newImage
      simp only [Walk.score,Score.rawTotal,Walk.realized,Walk.entered,dite_eq_left a.property,List.map_cons]
      rw [ih a tr goes]
      let seen := ((rest a).entered tr).map (fun v => v.base.task)
      let before := A.goodBook endS seen A.ordinaryFlag x
      have book : A.goodBook endS (s::seen) A.ordinaryFlag x=
          (if A.ordinaryFlag s && A.goodFlagNative s && decide (a.val=x) then
             tipCount (F s.read.guest) s.original else 0)+before := by
        unfold goodBook mass
        rw [List.map_cons,List.sum_cons,address]
        rfl
      change A.ordinaryHostRead x S s a.val+(before:Rat)/exactMean F=
        (A.goodBook endS (s::seen) A.ordinaryFlag x:Rat)/exactMean F
      rw [book,Rat.natCast_add]
      simp only [Rat.div_def,Rat.add_mul]
      by_cases dx : a.val=x
      · by_cases kind : A.ordinaryFlag s=true
        · have ord : s.original∈A.ordinarySites s.read.guest := of_decide_eq_true kind
          have g : A.goodFlagNative s=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).2
          simp [ordinaryHostRead,normalizedOrdinary,dx,kind,g,Rat.div_def]
        · have no := Bool.eq_false_iff.mpr kind
          simp [ordinaryHostRead,normalizedOrdinary,dx,no,Rat.zero_mul,Rat.zero_add]
      · simp [ordinaryHostRead,dx,Rat.zero_mul,Rat.zero_add]

/-- Run the existing adaptive tail selector on the true selected
walk; all extra tests are evaluated on that same word. If the
computed host means are ≤2, an overload would contradict one of
the selected host deviations, including overload on the last move. -/
/- Retain the positive host tests too: they already paid for the
no-stop certificate, and also pay the sharp upper estimate. -/
theorem select_native_no_stop_all
    {Qs P : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {dummy : Fin b} {policy : Policy P (.owners C.owners) F 3}
    (D : Walk.Certified (P:=P) (m:=.owners C.owners) (a:=dummy) (stop:=A.nativeStop ip true)
      (policy:=policy) (A.PolicyInvariant ip P X true) (A.carriedLedger ip X) (A.postTasks ip))
    (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B)
    (extra : List (Weighted.Test F 21 3 B)) (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (host : ∀ word,D.run.Reached word→∀ x,
      rowMass (D.walk.entered word) (fun v => v.forecast (A.ordinaryHostRead x))≤2)
    (further : ∀ e∈extra,∀ word,D.run.Reached word→((D.walk.score B0 e.read e.bounded).observed word).2≤2)
    (many : (4:Rat)*((b+extra.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K)
    (b0 : 0<b) (ρsmall : ρ≤(1:Rat)/2) (sizes : ∀ i,2≤(F i).size)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      ∀ e∈(List.finRange b).map (A.nativeHostTest t0 B B0 fit)++extra,∃ u,
        Program.Paid (P:=P) (mode:=.owners C.owners) (stop:=A.nativeStop ip true)
          e.read (A.carriedLedger ip X) (A.postTasks ip) word (D.walk.realized word) u ∧
        (if e.negative then ((D.walk.score B0 e.read e.bounded).observed word).2-u
          else u-((D.walk.score B0 e.read e.bounded).observed word).2)<z := by
  let test := A.nativeHostTest t0 B B0 fit
  let tests := (List.finRange b).map test++extra
  have means (e : Weighted.Test F 21 3 B) (em : e∈tests) (word : List (Fin b))
      (reach : D.run.Reached word) : ((D.walk.score B0 e.read e.bounded).observed word).2≤2 := by
    rcases List.mem_append.mp em with hs | tail
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hs
      rw [D.walk.observed_compensator word reach]
      exact host word reach x
    · exact further e tail word reach
  let stats (e : Weighted.Test F 21 3 B) := (D.walk.score B0 e.read e.bounded,e.negative)
  let all := tests.map stats
  have every (e : Score B D.run × Bool) (em : e∈all) (word : List (Fin b))
      (reach : D.run.Reached word) : (e.1.observed word).2≤2 := by
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp em
    exact means r rm word reach
  have count : (4:Rat)*(all.length:Rat)+1≤(2:Rat)^dyadicOrder N K := by
    simpa only [all,tests,List.length_append,List.length_map,List.length_finRange] using many
  obtain ⟨word,reach,good⟩ := tiny_select_trace B0 all N K z z0 size tiny every count
  let E := D.walk.realized word
  let paid := (D.walk.entered word).map (fun v => v.base.task)
  have cap (x : Fin b) : (A.goodBook E paid A.ordinaryFlag x:Rat)≤4*exactMean F := by
    have mem : test x∈tests := List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
    have mark := good (stats (test x)) (List.mem_map.mpr ⟨test x,mem,rfl⟩)
    let score := D.walk.score B0 (test x).read (test x).bounded
    have upper : (score.observed word).1<z := mark
    have middle : (score.observed word).2≤2 := means (test x) mem word reach
    have join := score.observed_parts word reach
    have total : score.rawTotal word≤4 := by grind
    have h := A.host_score_is_physical D.walk word reach t0 B B0 fit x
    change score.rawTotal word=(A.goodBook E paid A.ordinaryFlag x:Rat)/exactMean F at h
    rw [h] at total
    have amount := Rat.mul_le_mul_of_nonneg_right total (Rat.le_of_lt t0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)] at amount
    exact amount
  obtain ⟨left,hist,split,trace,closed,done⟩ :=
    A.native_endpoint ip sample D word reach t0 b0 ρsmall sizes upper tip
  have seen := A.seenTasks_eq ip sample trace split
  have safe : A.nativeStop ip true E=false := by
    unfold nativeStop
    rw [seen]
    simp only [Bool.true_and,decide_eq_false_iff_not]
    rintro ⟨x,px⟩
    exact (Rat.not_lt.mpr (cap x)) px
  refine ⟨word,reach,safe,done safe,?_⟩
  intro e em
  let score := D.walk.score B0 e.read e.bounded
  refine ⟨score.rawTotal word,D.walk.reached_paid word reach B0 e.read e.bounded,?_⟩
  have mark := good (stats e) (List.mem_map.mpr ⟨e,em,rfl⟩)
  have add := score.observed_parts word reach
  change (if e.negative then -(score.observed word).1 else (score.observed word).1)<z at mark
  change (if e.negative then (score.observed word).2-score.rawTotal word
    else score.rawTotal word-(score.observed word).2)<z
  cases h : e.negative <;> simp [h] at mark ⊢ <;> grind


theorem select_native_no_stop
    {Qs P : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {dummy : Fin b} {policy : Policy P (.owners C.owners) F 3}
    (D : Walk.Certified (P:=P) (m:=.owners C.owners) (a:=dummy) (stop:=A.nativeStop ip true)
      (policy:=policy) (A.PolicyInvariant ip P X true) (A.carriedLedger ip X) (A.postTasks ip))
    (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B)
    (extra : List (Weighted.Test F 21 3 B)) (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (host : ∀ word,D.run.Reached word→∀ x,
      rowMass (D.walk.entered word) (fun v => v.forecast (A.ordinaryHostRead x))≤2)
    (further : ∀ e∈extra,∀ word,D.run.Reached word→((D.walk.score B0 e.read e.bounded).observed word).2≤2)
    (many : (4:Rat)*((b+extra.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K)
    (b0 : 0<b) (ρsmall : ρ≤(1:Rat)/2) (sizes : ∀ i,2≤(F i).size)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      ∀ e∈extra,∃ u,
        Program.Paid (P:=P) (mode:=.owners C.owners) (stop:=A.nativeStop ip true)
          e.read (A.carriedLedger ip X) (A.postTasks ip) word (D.walk.realized word) u ∧
        (if e.negative then ((D.walk.score B0 e.read e.bounded).observed word).2-u
          else u-((D.walk.score B0 e.read e.bounded).observed word).2)<z := by
  obtain ⟨word,reach,safe,done,ans⟩ := A.select_native_no_stop_all ip sample D t0 B B0 fit extra N K
    z z0 z1 size tiny host further many b0 ρsmall sizes upper tip
  exact ⟨word,reach,safe,done,fun e em => ans e (List.mem_append_right _ em)⟩

/-- A genuinely non-stopped outcome of the given compiled tiny
ordinary walk. Any additional score tests accompany it on the very
same word; no alternate trajectory or finite scan is introduced. -/
theorem compiled_native_no_stop_all
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (d : Nat) (d0 : 0<d)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked
      sigma (slack (cellSize b j) d) mask)
    (small : ∀ j,slack (cellSize b j) d≤outlierScale R*(cellSize b j:Rat))
    (room : ∀ j,(44:Rat)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R)*(cellSize b j:Rat))
    (acc : 2904*((d:Rat)⁻¹)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R))
    (mean : ∀ j,A.ordinaryMean ip j≤(11:Rat)/10*exactMean F)
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B)
    (extra : List (Weighted.Test F 21 3 B)) (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (further : ∀ e∈extra,∀ word,D.run.Reached word→((D.walk.score B0 e.read e.bounded).observed word).2≤2)
    (many : (4:Rat)*((b+extra.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      ∀ e∈(List.finRange b).map (A.nativeHostTest t0 B B0 fit)++extra,∃ u,
        Program.Paid (P:=postLayout b large mask) (mode:=.owners C.owners) (stop:=A.nativeStop ip true)
          e.read (A.carriedLedger ip X) (A.postTasks ip) word (D.walk.realized word) u ∧
        (if e.negative then ((D.walk.score B0 e.read e.bounded).observed word).2-u
          else u-((D.walk.score B0 e.read e.bounded).observed word).2)<z := by
  apply A.select_native_no_stop_all ip sample D t0 B B0 fit extra N K z z0 z1 size tiny _
    further many (by omega) (Rat.le_trans ρtiny (by decide +kernel)) sizes upper tip
  intro word reach x
  have live := A.compiled_native_host_upper ip large mask sample dummy H t0 T0 big ρtiny
    sizes upper core tip initialBad micro d d0 check small room acc mean D word reach x
  have v : A.ordinaryCellMean ip (label x)≤(11:Rat)/10 := by
    unfold ordinaryCellMean
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
    exact mean _
  have hu := (H.weight_band x).2
  have hp := Rat.le_of_lt (H.positive x)
  have e := outlierScale_small R big
  have c := Rat.mul_le_mul_of_nonneg_left v hp
  have f := Rat.mul_le_mul_of_nonneg_right hu (by decide +kernel : (0:Rat)≤11/10)
  grind

theorem compiled_native_no_stop
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (d : Nat) (d0 : 0<d)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked
      sigma (slack (cellSize b j) d) mask)
    (small : ∀ j,slack (cellSize b j) d≤outlierScale R*(cellSize b j:Rat))
    (room : ∀ j,(44:Rat)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R)*(cellSize b j:Rat))
    (acc : 2904*((d:Rat)⁻¹)≤(outlierScale R*outlierScale R)*(outlierScale R*outlierScale R))
    (mean : ∀ j,A.ordinaryMean ip j≤(11:Rat)/10*exactMean F)
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (B : Rat) (B0 : 0≤B) (fit : (C.threshold:Rat)/exactMean F≤B)
    (extra : List (Weighted.Test F 21 3 B)) (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (further : ∀ e∈extra,∀ word,D.run.Reached word→((D.walk.score B0 e.read e.bounded).observed word).2≤2)
    (many : (4:Rat)*((b+extra.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      ∀ e∈extra,∃ u,
        Program.Paid (P:=postLayout b large mask) (mode:=.owners C.owners) (stop:=A.nativeStop ip true)
          e.read (A.carriedLedger ip X) (A.postTasks ip) word (D.walk.realized word) u ∧
        (if e.negative then ((D.walk.score B0 e.read e.bounded).observed word).2-u
          else u-((D.walk.score B0 e.read e.bounded).observed word).2)<z := by
  obtain ⟨word,reach,safe,done,ans⟩ := A.compiled_native_no_stop_all ip large mask sample dummy H
    t0 T0 big ρtiny sizes upper core tip initialBad micro d d0 check small room acc mean D B B0 fit
    extra N K z z0 z1 size tiny further many
  exact ⟨word,reach,safe,done,fun e em => ans e (List.mem_append_right _ em)⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
