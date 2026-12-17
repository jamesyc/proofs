module
public import BHPT.SmallCoreDiffuseDualNative

@[expose] public section

namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

theorem compiled_native_host_lower
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount)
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
    (word : List (Fin b)) (reach : D.run.Reached word)
    (safe : A.nativeStop ip true (D.walk.realized word)=false) (x : Fin b) :
    H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R≤
      rowMass (D.walk.entered word) (fun v => v.forecast (A.ordinaryHostRead x)) := by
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
      req.denominator v≤(1:Rat)/1000+2*ε := by
    change (if P.poolOf x=v.base.task.read.pool ∧ A.ordinaryFlag v.base.task=true then
      max ((95:Rat)/100000)
        (rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight/poolMass (P:=P) x)
      else sigma)≤_
    split
    · rename_i h
      have q0 := poolMass_pos (P:=P) x
      have z : rowMass (options P (.owners C.owners) v.base.before v.base.task) H.weight /
          poolMass (P:=P) x≤sigma+2*ε := by
        apply Rat.le_of_mul_le_mul_right _ q0
        rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
        exact ((paid v vm h.1 h.2).2 fg).2
      rw [Rat.max_def]
      unfold sigma at z
      have ep := Rat.le_of_lt εp
      split <;> grind
    · unfold sigma
      have ep := Rat.le_of_lt εp
      grind
  have maskP : A.ordinaryCellMean ip (label x)/1000-ε≤rowMass (D.walk.entered word) req.masked := by
    let q := (cellSize b (label x):Rat)
    have q0 : 0<q := Rat.natCast_pos.mpr (cell_pos b large _)
    change _≤rowMass (D.walk.entered word) (fun v => A.maskedTerm P x v.base.task)
    rw [D.walk.entered_task_exact word reach safe (A.maskedTerm P x)]
    have stock := A.actual_single_group ip P x (fun _ => 1)
    simp only [Rat.mul_one] at stock
    change rowMass (A.postTasks ip) (A.maskedTerm P x)=
      columnWeight (books (label x)) mask 0 x/poolMass (P:=P) x at stock
    have eq : poolMass (P:=P) x=q := by unfold poolMass; rw [post_pool_exact]; rfl
    rw [stock,eq]
    apply Rat.le_of_mul_le_mul_right _ q0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    have col := ((check (label x)).reads 0 x).1
    change sigma*totalWeight (books (label x)) 0-slack (cellSize b (label x)) d≤
      columnWeight (books (label x)) mask 0 x at col
    have total := A.ordinary_cell_mean_exact ip t0 sizes upper (label x)
    have eq2 : A.ordinaryCellMean ip (label x)*q=totalWeight (books (label x)) 0 := by
      rw [←total,Rat.div_mul_cancel (Rat.ne_of_gt q0)]
    have slackL := small (label x)
    change slack (cellSize b (label x)) d≤ε*q at slackL
    unfold sigma at col
    grind
  have out := H.badFlag_count large books mask ε εp (label x) d0 (check _) (room _) acc
  have bad := A.actual_bad_stock ip large mask t0 sizes upper x flag ε (Rat.le_of_lt εp) out
  have badP := Rat.le_trans (D.walk.entered_task_upper word reach (A.outlierTerm P x flag)
    (fun s _ => by unfold outlierTerm; split; decide; exact A.maskedTerm_nonneg t0 P x s)) bad
  have mu : A.ordinaryCellMean ip (label x)≤(11:Rat)/10 := by
    unfold ordinaryCellMean
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
    exact mean _
  have skip : rowMass (D.walk.entered word) req.missed≤ε := by
    have miss := A.compiled_native_missed_bound ip large mask sample D word reach safe
      t0 T0 big ρtiny sizes upper two core tip initialBad x (micro (label x))
    have bridge : req.missed=A.nativeMissed x := by
      funext v
      unfold TinyMeans.Reads.missed TinyMeans.Reads.masked nativeMissed
      change (if decide (x∈options P (.owners C.owners) v.base.before v.base.task) then 0 else
        A.maskedTerm P x v.base.task)=_
      unfold maskedTerm
      simp only [decide_eq_true_eq]
    rw [bridge]
    exact Rat.le_trans miss (missed_down R big)
  rw [rowMass_congr _ _ _ (fun v vm => (exact v vm).symm)]
  exact req.lower_list _ ε _ _ (Rat.le_of_lt εp) εs mu (Rat.le_of_lt (H.positive x))
    (H.weight_band x).2 good maskP badP skip


open Nibble

theorem paid_host_is_physical
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {stop : Ledger F 3→Bool}
    {S E : Ledger F 3} {L : List (Task F 21 3)} {tr : List (Fin b)} {v : Rat}
    (x : Fin b)
    (paid : Program.Paid (P:=P) (mode:=mode) (stop:=stop) (A.ordinaryHostRead x) S L tr E v)
    (alive : stop E=false) :
    v=(A.goodBook E L A.ordinaryFlag x:Rat)/exactMean F := by
  induction paid with
  | finish => simp [goodBook,mass,Rat.div_def,Rat.zero_mul]
  | freeze S L labels halted => simp [halted] at alive
  | move S s L ok a tr E v tail ih =>
    let moved := next P mode S s ok a
    let record := (one P mode S s ok a).recorded
    have live : s.original∈moved.block.live s.read.guest := record.liveHere ▸ List.mem_cons_self
    have absolute := (Program.used_if_not_stopped tail.forget alive).keeps_original _ _ live
    have addr : (E.block.placement s.read.guest).image s.original=a.val :=
      absolute.2.trans record.newImage
    rw [ih alive]
    let used := A.goodBook E L A.ordinaryFlag x
    have book : A.goodBook E (s::L) A.ordinaryFlag x=
       (if A.ordinaryFlag s && A.goodFlagNative s && decide (a.val=x) then
          tipCount (F s.read.guest) s.original else 0)+used := by
      unfold goodBook mass
      rw [List.map_cons,List.sum_cons,addr]
      rfl
    rw [book,Rat.natCast_add]
    dsimp only [used]
    simp only [Rat.div_def,Rat.add_mul]
    by_cases same : a.val=x
    · by_cases chosen : A.ordinaryFlag s=true
      · have ord : s.original∈A.ordinarySites s.read.guest := of_decide_eq_true chosen
        have g : A.goodFlagNative s=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).2
        simp [ordinaryHostRead,normalizedOrdinary,same,chosen,g,Rat.div_def]
      · have no := Bool.eq_false_iff.mpr chosen
        simp [ordinaryHostRead,normalizedOrdinary,same,no,Rat.zero_mul,Rat.zero_add]
    · simp [ordinaryHostRead,same,Rat.zero_mul,Rat.zero_add]


/-- Both host estimates and the pair cap hold on a common trajectory.
The upper host scores are the no-stop tests, not another event. -/
theorem compiled_native_no_stop_host_pair_bands
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount)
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
    (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (many : (4:Rat)*((b+b+b*b:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      (∀ x : Fin b, (H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z)*exactMean F <
        (A.goodBook (D.walk.realized word) (A.postTasks ip) A.ordinaryFlag x:Rat)) ∧
      (∀ x : Fin b, (A.goodBook (D.walk.realized word) (A.postTasks ip) A.ordinaryFlag x:Rat)<
        (H.weight x*A.ordinaryCellMean ip (label x)+12500*outlierScale R+z)*exactMean F) ∧
      ∀ x y : Fin b,x≠y→
        (A.goodBook (D.walk.realized word) (A.postTasks ip)
          (fun s => A.ordinaryFlag s && decide (y∈(D.walk.realized word).block.occupied s.read.guest)) x:Rat)<
            ((3:Rat)/1000+z)*exactMean F := by
  let P := postLayout b large mask
  let test := A.nativePairTest t0 B B0 fit P
  let host (x : Fin b) : Weighted.Test F 21 3 B := { A.nativeHostTest t0 B B0 fit x with negative := true }
  let pairs := A.nativePairTests t0 B B0 fit P
  let tests := (List.finRange b).map host ++ pairs
  have eps := outlierScale_small R big
  have err j : slack (cellSize b j) d≤((1:Rat)/10^8)*(cellSize b j:Rat) :=
    Rat.le_trans (small j) (Rat.mul_le_mul_of_nonneg_right eps Rat.natCast_nonneg)
  have forecast (word : List (Fin b)) (reaches : D.run.Reached word) (x y : Fin b) (ne : x≠y) :
      ((D.walk.score B0 (test x y).read (test x y).bounded).observed word).2≤(3:Rat)/1000 := by
    rw [D.walk.observed_compensator word reaches]
    exact A.compiled_native_pair_forecast ip large mask sample dummy H t0 T0 big ρtiny sizes upper
      core tip initialBad micro (fun j => slack (cellSize b j) d) check err mean D word reaches x y ne
  have further (e : Weighted.Test F 21 3 B) (em : e∈tests) (word : List (Fin b))
      (reaches : D.run.Reached word) : ((D.walk.score B0 e.read e.bounded).observed word).2≤2 := by
    rcases List.mem_append.mp em with yes | yes
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp yes
      rw [D.walk.observed_compensator word reaches]
      have h := A.compiled_native_host_upper ip large mask sample dummy H t0 T0 big ρtiny sizes upper
        core tip initialBad micro d d0 check small room acc mean D word reaches x
      have v : A.ordinaryCellMean ip (label x)≤(11:Rat)/10 := by
        unfold ordinaryCellMean
        apply Rat.le_of_mul_le_mul_right _ t0
        rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
        exact mean _
      have hu := (H.weight_band x).2
      have hp := Rat.le_of_lt (H.positive x)
      have c := Rat.mul_le_mul_of_nonneg_left v hp
      have f := Rat.mul_le_mul_of_nonneg_right hu (by decide +kernel : (0:Rat)≤11/10)
      exact Rat.le_trans h (by grind)
    · obtain ⟨x,_,ey⟩ := List.mem_flatMap.mp yes
      obtain ⟨y,ym,rfl⟩ := List.mem_map.mp ey
      exact Rat.le_trans (forecast word reaches x y (of_decide_eq_true (List.mem_filter.mp ym).2)) (by decide +kernel)
  have ordered : tests.length≤b+b*b := by
    simp only [tests,List.length_append,List.length_map,List.length_finRange]
    exact Nat.add_le_add_left (A.pairTests_length t0 B B0 fit P) b
  have n : ((b+tests.length:Nat):Rat)≤((b+b+b*b:Nat):Rat) := by
    apply Rat.natCast_le_natCast.mpr
    omega
  have card : (4:Rat)*((b+tests.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K := by
    exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left n (by decide +kernel))) many
  obtain ⟨word,reach,safe,finish,allTests⟩ := A.compiled_native_no_stop_all ip large mask sample dummy H t0 T0 big
    ρtiny sizes upper core tip initialBad micro d d0 check small room acc mean D B B0 fit tests N K z z0 z1
    size tiny further card
  have answers (e : Weighted.Test F 21 3 B) (em : e∈tests) :=
    allTests e (List.mem_append_right _ em)
  let E := D.walk.realized word
  have lower (x : Fin b) : (H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z)*exactMean F <
        (A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat) := by
    have member : host x∈tests := List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
    obtain ⟨cost,paid,error⟩ := answers (host x) member
    change ((D.walk.score B0 (host x).read (host x).bounded).observed word).2-cost<z at error
    rw [D.walk.observed_compensator word reach] at error
    have f := A.compiled_native_host_lower ip large mask sample dummy H t0 T0 big ρtiny sizes upper
      two core tip initialBad micro d d0 check small room acc mean D word reach safe x
    have l : H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z<cost := by
      change rowMass (D.walk.entered word) (fun v => v.forecast (A.ordinaryHostRead x))-cost<z at error
      grind
    have mul := Rat.mul_lt_mul_of_pos_right l t0
    rw [A.paid_host_is_physical x paid safe,Rat.div_mul_cancel (Rat.ne_of_gt t0)] at mul
    exact mul
  have high (x : Fin b) : (A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat)<
      (H.weight x*A.ordinaryCellMean ip (label x)+12500*outlierScale R+z)*exactMean F := by
    let pos := A.nativeHostTest t0 B B0 fit x
    obtain ⟨cost,paid,error⟩ := allTests pos (List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
    change cost-((D.walk.score B0 pos.read pos.bounded).observed word).2<z at error
    rw [D.walk.observed_compensator word reach] at error
    have f := A.compiled_native_host_upper ip large mask sample dummy H t0 T0 big ρtiny sizes upper
      core tip initialBad micro d d0 check small room acc mean D word reach x
    have l : cost<H.weight x*A.ordinaryCellMean ip (label x)+12500*outlierScale R+z := by
      change cost-rowMass (D.walk.entered word) (fun v => v.forecast (A.ordinaryHostRead x))<z at error
      grind
    have mul := Rat.mul_lt_mul_of_pos_right l t0
    rw [A.paid_host_is_physical x paid safe,Rat.div_mul_cancel (Rat.ne_of_gt t0)] at mul
    exact mul
  refine ⟨word,reach,safe,finish,lower,high,?_⟩
  intro x y ne
  obtain ⟨cost,paid,error⟩ := answers (test x y)
    (List.mem_append_right _ (A.pair_test_member t0 B B0 fit P x y ne))
  have trace := Program.used_if_not_stopped paid.forget safe
  have exactCost := A.paid_pair_is_physical x y paid safe
  have cmp := A.core_pair_le_mask_pair ip large mask sample trace x y
  have shape := forecast word reach x y ne
  change cost-((D.walk.score B0 (test x y).read (test x y).bounded).observed word).2<z at error
  have total : cost<(3:Rat)/1000+z := by grind
  have val := Rat.mul_lt_mul_of_pos_right total t0
  change cost*exactMean F<((3:Rat)/1000+z)*exactMean F at val
  change cost=(A.goodBook E (A.postTasks ip)
    (fun s => A.ordinaryFlag s && mask s.read.guest y) x:Rat)/exactMean F at exactCost
  rw [exactCost,Rat.div_mul_cancel (Rat.ne_of_gt t0)] at val
  have cm := Rat.natCast_le_natCast.mpr cmp
  grind



theorem compiled_native_no_stop_host_pairs
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (dummy : Fin b) (H : TiltFamily b)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount)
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
    (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (many : (4:Rat)*((b+b+b*b:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      (∀ x : Fin b, (H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z)*exactMean F <
        (A.goodBook (D.walk.realized word) (A.postTasks ip) A.ordinaryFlag x:Rat)) ∧
      ∀ x y : Fin b,x≠y→
        (A.goodBook (D.walk.realized word) (A.postTasks ip)
          (fun s => A.ordinaryFlag s && decide (y∈(D.walk.realized word).block.occupied s.read.guest)) x:Rat)<
            ((3:Rat)/1000+z)*exactMean F := by

  obtain ⟨word,reach,safe,done,lo,_,pairs⟩ := A.compiled_native_no_stop_host_pair_bands ip
    large mask sample dummy H t0 T0 big ρtiny sizes upper two core tip initialBad micro
    d d0 check small room acc mean D B B0 fit N K z z0 z1 size tiny many
  exact ⟨word,reach,safe,done,lo,pairs⟩

theorem native_host_lower_paper (H : TiltFamily b) (E : Ledger F 3) (x : Fin b) (z : Rat)
   (t0 : 0<exactMean F) (Rlarge : 1000000≤R) (zsmall : z≤(1:Rat)/1000)
   (mean : (92:Rat)/100*exactMean F≤A.ordinaryMean ip (label x))
   (paid : (H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z)*exactMean F<
      (A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat)) :
    (90:Rat)/100*exactMean F≤(A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat) := by
  have μ : (92:Rat)/100≤A.ordinaryCellMean ip (label x) := by
    unfold ordinaryCellMean
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt t0)]
    exact mean
  have comp := Rat.mul_le_mul_of_nonneg_left μ (Rat.le_of_lt (H.positive x))
  have coeff := Rat.mul_le_mul_of_nonneg_right (H.weight_band x).1
    (by decide +kernel : (0:Rat)≤92/100)
  have eps := outlierScale_small R Rlarge
  have control : (90:Rat)/100≤H.weight x*A.ordinaryCellMean ip (label x)-12500*outlierScale R-z := by
    grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right control (Rat.le_of_lt t0)) (Rat.le_of_lt paid)

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
