module
public import BHPT.SmallCoreDiffuseStoppedNative

@[expose] public section

/-! Forecast the entire ordinary pair column on each reached word of
the actual stopped process, in exact rational mean units. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def normalizedOrdinary (s : Task F 21 3) : Rat :=
  if A.ordinaryFlag s then (tipCount (F s.read.guest) s.original:Rat)/exactMean F else 0

theorem normalized_ordinary_nonneg (t0 : 0<exactMean F) (s : Task F 21 3) :
    0≤A.normalizedOrdinary s := by
  unfold normalizedOrdinary
  split
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr t0))
  · decide

noncomputable def ordinaryCell (j : Fin 21) (i : Fin b) : Rat :=
  rowMass (A.ordinarySites i) (fun u => if ip i u=j then (tipCount (F i) u:Rat)/exactMean F else 0)

private theorem ordinaryCell_nonneg (t0 : 0<exactMean F) (j : Fin 21) (i : Fin b) :
    0≤A.ordinaryCell ip j i := by
  have h := rowMass_le (A.ordinarySites i) (fun _ => 0)
    (fun u => if ip i u=j then (tipCount (F i) u:Rat)/exactMean F else 0) (fun u _ => by
      split
      · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr t0))
      · decide)
  rwa [rowMass_const,Rat.zero_mul] at h

theorem ordinaryCell_cap (t0 : 0<exactMean F) (j : Fin 21) (i : Fin b)
    (size : 2≤(F i).size) (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    A.ordinaryCell ip j i≤(101:Rat)/100 := by
  have nd := (order_distinct (F i) (A.root i) (C.initial.live i)).filter (fun u =>
    decide (i∉C.labels.all ∧ u∉A.sites i ∧ tipCount (F i) u≤C.threshold) &&
      good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u)
  have stock := SiteInventory.mass_subset nd ((List.nodup_finRange _).filter _)
    (fun u um => A.ordinary_core i u um) (fun u => (tipCount (F i) u:Rat)) (fun _ _ => Rat.natCast_nonneg)
  change rowMass (A.ordinarySites i) _≤rowMass (F i).coreLabels _ at stock
  rw [rowMass_nat (F i).coreLabels] at stock
  have tt := tip_partition (F i) size
  have caps : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
  have c := Rat.le_trans stock (Rat.le_trans (Rat.natCast_le_natCast.mpr caps) upper)
  have sub := rowMass_le (A.ordinarySites i)
    (fun u => if ip i u=j then (tipCount (F i) u:Rat)/exactMean F else 0)
    (fun u => (exactMean F)⁻¹*(tipCount (F i) u:Rat)) (fun u _ => by
      split
      · rw [Rat.div_def,Rat.mul_comm]
        exact Rat.le_refl
      · exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr t0)) Rat.natCast_nonneg)
  rw [rowMass_scale] at sub
  apply Rat.le_trans sub
  apply Rat.le_of_mul_le_mul_right _ t0
  rw [Rat.mul_comm ((exactMean F)⁻¹),Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt t0),Rat.mul_one]
  exact c

/-- The ordinary row of the mask stock is constructed from the exact
original sites; no arbitrary comparison list is introduced. -/
noncomputable def pairBook (t0 : 0<exactMean F)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (j : Fin 21) : WeightBook b :=
  ⟨fun g i => if g=0 then A.ordinaryCell ip j i else 0,
    fun g i => by split; exact A.ordinaryCell_nonneg ip t0 j i; decide,
    fun g i => by split; exact Rat.le_trans (A.ordinaryCell_cap ip t0 j i (sizes i) (upper i)) (by decide +kernel); decide⟩

private theorem ordinary_in_later (i : Fin b) (u : Fin (F i).order) (um : u∈A.ordinarySites i) :
    u∈A.laterSites i := by
  have e := List.mem_filter.mp um
  have f := of_decide_eq_true (Bool.and_eq_true_iff.mp e.2).1
  exact (A.later_site i u).mpr ⟨e.1,f.2.1⟩

private theorem later_ordinary_perm (i : Fin b) :
    ((A.laterSites i).filter (fun u => decide (u∈A.ordinarySites i))).Perm (A.ordinarySites i) := by
  have nd := (List.nodup_append.mp ((A.full_order i).symm ▸ order_distinct _ _ _)).2.1
  apply (List.perm_ext_iff_of_nodup (nd.filter _) ((order_distinct _ _ _).filter _)).mpr
  intro u
  rw [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨A.ordinary_in_later i u h,h⟩⟩

theorem ordinary_fold (j : Fin 21) (g : Fin b→Rat) :
    rowMass (A.postTasks ip) (fun s => if s.read.pool=j then A.normalizedOrdinary s*g s.read.guest else 0)=
      rowMass (List.finRange b) (fun i => A.ordinaryCell ip j i*g i) := by
  unfold postTasks
  rw [SampleFactorial.rowMass_flatMap]
  apply rowMass_congr
  intro i _
  rw [rowMass_map]
  let f (u : Fin (F i).order) := if ip i u=j then (tipCount (F i) u:Rat)/exactMean F*g i else 0
  have convert (u : Fin (F i).order) : 
      (if (A.postTask ip i u).read.pool=j then A.normalizedOrdinary (A.postTask ip i u)*g (A.postTask ip i u).read.guest else 0)=
      if decide (u∈A.ordinarySites i) then f u else 0 := by
    change (if ip i u=j then (if decide (u∈A.ordinarySites i) then (tipCount (F i) u:Rat)/exactMean F else 0)*g i else 0)=_
    by_cases same : ip i u=j <;> by_cases on : u∈A.ordinarySites i <;> simp [f,same,on,Rat.zero_mul]
  rw [rowMass_congr _ _ _ (fun u _ => convert u),←rowMass_filter,rowMass_perm (A.later_ordinary_perm i)]
  unfold ordinaryCell
  rw [Rat.mul_comm,←rowMass_scale]
  apply rowMass_congr
  intro u _
  by_cases same : ip i u=j <;> simp [f,same,Rat.mul_comm,Rat.mul_zero]

theorem compiled_pair_column (t0 : 0<exactMean F)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (mask : Fin b→Fin b→Bool) (j : Fin 21) (x y : Fin b) :
    columnJoint (A.pairBook ip t0 sizes upper j) mask 0 x y=
      rowMass (A.postTasks ip) (fun s =>
        if s.read.pool=j ∧ mask s.read.guest x=true ∧ mask s.read.guest y=true then A.normalizedOrdinary s else 0) := by
  change rowMass (List.finRange b) (fun i => A.ordinaryCell ip j i*(bit mask i x*bit mask i y))=_
  rw [←A.ordinary_fold ip]
  apply rowMass_congr
  intro s _
  by_cases same : s.read.pool=j <;> cases mx : mask s.read.guest x <;>
    cases my : mask s.read.guest y <;> simp [same,mx,my,bit,Rat.mul_zero,Rat.mul_one]

theorem compiled_total_column (t0 : 0<exactMean F)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (large : 462≤b) (j : Fin 21) (mean : A.ordinaryMean ip j≤(11:Rat)/10*exactMean F) :
    totalWeight (A.pairBook ip t0 sizes upper j) 0≤(11:Rat)/10*(cellSize b j:Rat) := by
  let K := (List.finRange b)
  let q := (cellSize b j:Rat)
  have q0 : 0<q := Rat.natCast_pos.mpr (cell_pos b large j)
  let cell (i : Fin b) := rowMass (A.ordinarySites i) (fun u => if ip i u=j then (tipCount (F i) u:Rat) else 0)
  have h (i : Fin b) : A.ordinaryCell ip j i=(exactMean F)⁻¹*cell i := by
    unfold ordinaryCell cell
    rw [←rowMass_scale]
    apply rowMass_congr
    intro u _
    by_cases e : ip i u=j <;> simp [e,Rat.div_def,Rat.mul_comm]
  change rowMass K (A.ordinaryCell ip j)≤_
  rw [rowMass_congr _ _ _ (fun i _ => h i),rowMass_scale]
  have mass : rowMass K cell/q=A.ordinaryMean ip j := rfl
  have mult := Rat.mul_le_mul_of_nonneg_right mean (Rat.le_of_lt q0)
  rw [←mass,Rat.div_mul_cancel (Rat.ne_of_gt q0)] at mult
  apply Rat.le_of_mul_le_mul_right _ t0
  have cancel : (exactMean F)⁻¹*rowMass K cell*exactMean F=rowMass K cell := by
    rw [Rat.mul_comm ((exactMean F)⁻¹),Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt t0),Rat.mul_one]
  rw [cancel]
  grind


open TinyMeans

noncomputable def ordinaryPairRead (P : SampleFactorial.PoolLayout b 21) (x y : Fin b)
    (_ : Ledger F 3) (s : Task F 21 3) (z : Fin b) : Rat :=
  if z=x ∧ P.mask s.read.guest y=true then A.normalizedOrdinary s else 0

private noncomputable def pairStockTerm (P : SampleFactorial.PoolLayout b 21) (x y : Fin b)
    (s : Task F 21 3) : Rat :=
  if s.read.pool=P.poolOf x ∧ P.mask s.read.guest x=true ∧ P.mask s.read.guest y=true then
    A.normalizedOrdinary s/poolMass (P:=P) x else 0

private noncomputable def pairReads (P : SampleFactorial.PoolLayout b 21)
    (H : TiltFamily b) (tiny : Bool) (X : Ledger F 3) (t0 : 0<exactMean F) (x y : Fin b) :
    TinyMeans.Reads (Entered (choosePolicy P (.owners C.owners) (A.nativeKind tiny)
      H.weight H.positive (A.nativePrice ip X))) where
  mass v := A.normalizedOrdinary v.base.task/poolMass (P:=P) x
  mass0 v := Rat.mul_nonneg (A.normalized_ordinary_nonneg t0 v.base.task)
    (Rat.le_of_lt (Rat.inv_pos.mpr (poolMass_pos (P:=P) x)))
  inMask v := P.allows v.base.task.read.guest v.base.task.read.pool x
  offered v := decide (x∈options P (.owners C.owners) v.base.before v.base.task)
  goodRow _ := true
  secondMask v := P.mask v.base.task.read.guest y
  denominator v := max ((95:Rat)/100000)
    (rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight/poolMass (P:=P) x)
  withinMask v h := option_in_mask P (.owners C.owners) v.base.before v.base.task x (of_decide_eq_true h)
  denomLow v := by rw [Rat.max_def]; split <;> grind

private theorem pairReads_double (P : SampleFactorial.PoolLayout b 21)
    (H : TiltFamily b) (tiny : Bool) (X : Ledger F 3) (t0 : 0<exactMean F) (x y : Fin b)
    (v : Entered (choosePolicy P (.owners C.owners) (A.nativeKind tiny)
      H.weight H.positive (A.nativePrice ip X))) :
    (A.pairReads ip P H tiny X t0 x y).double v=A.pairStockTerm P x y v.base.task := by
  change (if P.mask v.base.task.read.guest y then
      (if decide (P.poolOf x=v.base.task.read.pool) && P.mask v.base.task.read.guest x then
        A.normalizedOrdinary v.base.task/poolMass (P:=P) x else 0) else 0)=_
  unfold pairStockTerm
  by_cases cell : P.poolOf x=v.base.task.read.pool
  · rw [cell]
    cases atX : P.mask v.base.task.read.guest x <;> cases atY : P.mask v.base.task.read.guest y <;>
      simp
  · have diff : v.base.task.read.pool≠P.poolOf x := fun h => cell h.symm
    simp [cell,diff]

private theorem pairReads_exact (P : SampleFactorial.PoolLayout b 21)
    (H : TiltFamily b) (X : Ledger F 3) (t0 : 0<exactMean F) (x y : Fin b)
    (v : Entered (choosePolicy P (.owners C.owners) (A.nativeKind true)
      H.weight H.positive (A.nativePrice ip X)))
    (paid : x∈options P (.owners C.owners) v.base.before v.base.task→A.ordinaryFlag v.base.task=true→
      (95:Rat)/100000*poolMass (P:=P) x≤
        rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight) :
    (A.pairReads ip P H true X t0 x y).joint (H.weight x) v =
      v.forecast (A.ordinaryPairRead P x y) := by
  let task := v.base.task
  let O := options P (.owners C.owners) v.base.before task
  by_cases ord : A.ordinaryFlag task=true
  · have native : task.original∈A.ordinarySites task.read.guest := of_decide_eq_true ord
    have g : A.goodFlagNative task=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp native).2).2
    have kind : A.nativeKind true task=.proportional := by simp [nativeKind,g,ord]
    have paidN := v.actual_weighted kind (fun _ s => A.normalizedOrdinary s) x
    cases second : P.mask task.read.guest y
    · rw [v.forecast_zero (A.ordinaryPairRead P x y) (fun z => by
        change (if z=x ∧ P.mask task.read.guest y=true then _ else 0)=0
        simp [second])]
      change (if P.mask task.read.guest y then _ else 0)=0
      simp [second]
    · have drift : v.forecast (A.ordinaryPairRead P x y)=
          v.forecast (fun _ s z => if z=x then A.normalizedOrdinary s else 0) := by
        unfold Entered.forecast
        apply v.row.law.average_eq
        intro z
        change (if z.val=x ∧ P.mask task.read.guest y=true then _ else 0)=(if z.val=x then _ else 0)
        simp [second]
      rw [drift,paidN]
      change (if P.mask task.read.guest y then
        (if decide (x∈O) then A.normalizedOrdinary task/poolMass (P:=P) x*H.weight x/
          max ((95:Rat)/100000) (rowMass O H.weight/poolMass (P:=P) x) else 0) else 0)=_
      rw [ite_eq_left second]
      by_cases xm : x∈O
      · have q0 := poolMass_pos (P:=P) x
        have d := paid xm ord
        have d1 : (95:Rat)/100000≤rowMass O H.weight/poolMass (P:=P) x := by
          apply Rat.le_of_mul_le_mul_right _ q0
          rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
          exact d
        change _=(if x∈O then _ else 0)
        rw [ite_eq_left (decide_eq_true xm),ite_eq_left xm,Rat.max_def,ite_eq_left d1]
        exact normalized_ratio _ _ _ _ q0
      · change _=(if x∈O then _ else 0)
        simp [xm]
  · have z : A.normalizedOrdinary task=0 := by simp [normalizedOrdinary,ord]
    rw [v.forecast_zero (A.ordinaryPairRead P x y) (fun w => by
      change (if w=x ∧ P.mask task.read.guest y=true then A.normalizedOrdinary task else 0)=0
      simp [z])]
    change (if P.mask task.read.guest y then _ else 0)=0
    change A.normalizedOrdinary v.base.task=0 at z
    simp [Reads.mean,pairReads,z,Rat.div_def,Rat.zero_mul]

theorem pair_forecast_of_entered
    (large : 462≤b) (mask : Fin b→Fin b→Bool)
    (H : TiltFamily b) (X : Ledger F 3) (t0 : 0<exactMean F)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    {dummy : Fin b} {run : Weighted.Run b (A.postTasks ip).length}
    (D : Walk (postLayout b large mask) (.owners C.owners) dummy (A.nativeStop ip true)
      (choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.carriedLedger ip X) (A.postTasks ip) run)
    (word : List (Fin b)) (reach : run.Reached word)
    (x y : Fin b) (ne : x≠y) (err : Rat)
    (check : (CyclicCells.pool b large (A.pairBook ip t0 sizes upper) (label x)).Checked sigma err mask)
    (small : err≤((1:Rat)/10^8)*(cellSize b (label x):Rat))
    (mean : A.ordinaryMean ip (label x)≤(11:Rat)/10*exactMean F)
    (floor : ∀ v∈D.entered word,
      x∈options (postLayout b large mask) (.owners C.owners) v.base.before v.base.task→
      A.ordinaryFlag v.base.task=true→
      (95:Rat)/100000*poolMass (P:=postLayout b large mask) x≤
        rowMass (options (postLayout b large mask) (.owners C.owners) v.base.before v.base.task) H.weight) :
    rowMass (D.entered word) (fun v =>
      v.forecast (A.ordinaryPairRead (postLayout b large mask) x y))≤(3:Rat)/1000 := by
  let P := postLayout b large mask
  let req := A.pairReads ip P H true X t0 x y
  let q := poolMass (P:=P) x
  have q0 : 0<q := poolMass_pos (P:=P) x
  have j : P.poolOf x=label x := rfl
  have qEq : q=(cellSize b (label x):Rat) := by
    unfold q poolMass
    rw [j,post_pool_exact]
  have exactMeanPair := (check.joint 0 x y ne)
  have total := A.compiled_total_column ip t0 sizes upper large (label x) mean
  change columnJoint (A.pairBook ip t0 sizes upper (label x)) mask 0 x y≤
    sigma*sigma*totalWeight (A.pairBook ip t0 sizes upper (label x)) 0+err at exactMeanPair
  rw [A.compiled_pair_column ip t0 sizes upper] at exactMeanPair
  have cost : rowMass (A.postTasks ip) (A.pairStockTerm P x y)≤(2:Rat)/10^6+1/10^8 := by
    apply Rat.le_of_mul_le_mul_right _ q0
    have identity : rowMass (A.postTasks ip) (A.pairStockTerm P x y)*q=
        rowMass (A.postTasks ip) (fun s => if s.read.pool=label x ∧ mask s.read.guest x=true ∧
          mask s.read.guest y=true then A.normalizedOrdinary s else 0) := by
      rw [Rat.mul_comm,←rowMass_scale]
      apply rowMass_congr
      intro s _
      unfold pairStockTerm
      change q*(if s.read.pool=label x ∧ mask s.read.guest x=true ∧ mask s.read.guest y=true then
        A.normalizedOrdinary s/q else 0)=_
      split
      · rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt q0)]
      · rw [Rat.mul_zero]
    rw [identity,qEq]
    unfold sigma at exactMeanPair
    grind
  have nonneg (s : Task F 21 3) (_ : s∈A.postTasks ip) : 0≤A.pairStockTerm P x y s := by
    unfold pairStockTerm
    split
    · exact Rat.mul_nonneg (A.normalized_ordinary_nonneg t0 s)
        (Rat.le_of_lt (Rat.inv_pos.mpr q0))
    · decide
  have stock := Rat.le_trans (D.entered_task_upper word reach (A.pairStockTerm P x y) nonneg) cost
  have double : rowMass (D.entered word) req.double≤(2:Rat)/10^6+1/10^8 := by
    rwa [rowMass_congr _ _ _ (fun v _ => A.pairReads_double ip P H true X t0 x y v)]
  rw [rowMass_congr _ _ _ (fun v vm => (A.pairReads_exact ip P H X t0 x y v (floor v vm)).symm)]
  exact req.joint_list _ _ _ Rat.le_refl (Rat.le_of_lt (H.positive x)) (H.weight_band x).2 double


theorem compiled_entered_plate (large : 462≤b) (mask : Fin b→Fin b→Bool)
    {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (err : Fin 21→Rat)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked sigma (err j) mask)
    (small : ∀ j,err j≤((1:Rat)/10^8)*(cellSize b j:Rat))
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word) (x : Fin b)
    (v : Entered (choosePolicy (postLayout b large mask) (.owners C.owners)
      (A.nativeKind true) H.weight H.positive (A.nativePrice ip X)))
    (vm : v∈D.walk.entered word)
    (cell : (postLayout b large mask).poolOf x=v.base.task.read.pool)
    (ordinary : A.ordinaryFlag v.base.task=true) :
    let P := postLayout b large mask
    let O := options P (.owners C.owners) v.base.before v.base.task
    let q := poolMass (P:=P) x
    (95:Rat)/100*sigma*q≤rowMass O H.weight ∧
    (H.goodFlag large (A.pairBook ip t0 sizes upper) mask (outlierScale R)
      (label x) v.base.task.read.guest=true →
      (sigma-2*outlierScale R)*q≤rowMass O H.weight ∧
      rowMass O H.weight≤(sigma+2*outlierScale R)*q) := by
  let P := postLayout b large mask
  let m := Mode.owners C.owners
  let books := A.pairBook ip t0 sizes upper
  obtain ⟨left,inv,alive⟩ := D.entered_at word reach v vm
  obtain ⟨done,history,split,kept⟩ := inv
  have listed : v.base.task∈A.postTasks ip := split ▸ List.mem_append_right _ List.mem_cons_self
  have good : A.goodFlagNative v.base.task=true :=
    (Bool.and_eq_true_iff.mp (List.mem_filter.mp (of_decide_eq_true ordinary)).2).2
  obtain ⟨i,u,um,eq⟩ := (A.post_task_iff ip _).mp listed
  have cut : A.postTasks ip=done++A.postTask ip i u::left := eq ▸ split
  have e0 : (0:Rat)≤(cellSize b (ip i u):Rat) := Rat.natCast_nonneg
  have es : err (ip i u)≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat) :=
    Rat.le_trans (small _) (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) e0)
  have ready := A.scheduled_guarded_next ip large mask books sample kept i u cut t0 T0 big ρtiny
    sizes upper core tip initialBad (micro _) (err _) (check _) es
  have clear := ready.2.2 (eq ▸ good)
  have bound := (native_plate_bounds H large mask books m v.base.before (A.postTask ip i u)
    (outlierScale R) _ clear.1 (core_loss_tiny R (cellSize b (ip i u)) big) clear.2)
  have Cq : poolMass (P:=P) x=(cellSize b (ip i u):Rat) := by
    unfold poolMass
    rw [cell,eq,post_pool_exact]
    rfl
  change poolMass (P:=P) x=(cellSize b (ip i u):Rat) at Cq
  have same : label x=ip i u := by rw [eq] at cell; exact cell
  dsimp only
  rw [Cq,eq,same]
  exact bound


/-- The whole paired weighted forecast at two distinct physical
labels, from one actual compiled walk, on every reached word even
when stopped. The matrix check uses the literal ordinary inventory
book which is also used in the eligibility proof. -/
theorem compiled_native_pair_forecast (large : 462≤b) (mask : Fin b→Fin b→Bool)
    {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (err : Fin 21→Rat)
    (check : ∀ j,(CyclicCells.pool b large (A.pairBook ip t0 sizes upper) j).Checked sigma (err j) mask)
    (small : ∀ j,err j≤((1:Rat)/10^8)*(cellSize b j:Rat))
    (mean : ∀ j,A.ordinaryMean ip j≤(11:Rat)/10*exactMean F)
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip true)
      (policy:=choosePolicy _ _ (A.nativeKind true) H.weight H.positive (A.nativePrice ip X))
      (A.PolicyInvariant ip (postLayout b large mask) X true) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word) (x y : Fin b) (ne : x≠y) :
    rowMass (D.walk.entered word) (fun v =>
      v.forecast (A.ordinaryPairRead (postLayout b large mask) x y))≤(3:Rat)/1000 := by
  let P := postLayout b large mask
  let m := Mode.owners C.owners
  let books := A.pairBook ip t0 sizes upper
  apply A.pair_forecast_of_entered ip large mask H X t0 sizes upper D.walk word reach x y ne
    (err (label x)) (check _) (small _) (mean _)
  intro v vm offered ordinary
  have slot : decide (P.poolOf x=v.base.task.read.pool)=true :=
    (Bool.and_eq_true_iff.mp (option_in_mask P m _ _ _ offered)).1
  have b := (A.compiled_entered_plate ip large mask sample dummy H t0 T0 big ρtiny sizes upper core tip
    initialBad micro err check small D word reach x v vm (of_decide_eq_true slot) ordinary).1
  simpa only [show (95:Rat)/100*sigma=(95:Rat)/100000 by decide +kernel] using b

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
