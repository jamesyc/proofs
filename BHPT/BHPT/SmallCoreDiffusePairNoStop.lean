module
public import BHPT.SmallCoreDiffuseHostForecast

@[expose] public section

/-! Check all physical paired scores as additional tests on the
same native no-stop word. The terminal bound concerns actual core
membership, not an independent collection of masked draws. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape Nibble
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

theorem ordinary_pair_read_bound (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (P : SampleFactorial.PoolLayout b 21) (x y : Fin b)
    (E : Ledger F 3) (s : Task F 21 3) (z : Fin b) :
    0≤A.ordinaryPairRead P x y E s z ∧ A.ordinaryPairRead P x y E s z≤B := by
  unfold ordinaryPairRead
  by_cases good : z=x ∧ P.mask s.read.guest y=true
  · have yes := A.ordinary_host_read_bound t0 B B0 fit x E s z
    simpa [ordinaryHostRead,good,good.1] using yes
  · simp [good,B0]

noncomputable def nativePairTest (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (P : SampleFactorial.PoolLayout b 21)
    (x y : Fin b) : Weighted.Test F 21 3 B :=
  ⟨A.ordinaryPairRead P x y,A.ordinary_pair_read_bound t0 B B0 fit P x y,false⟩

noncomputable def nativePairTests (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (P : SampleFactorial.PoolLayout b 21) :
    List (Weighted.Test F 21 3 B) :=
  (List.finRange b).flatMap fun x =>
    ((List.finRange b).filter (fun y => decide (x≠y))).map (A.nativePairTest t0 B B0 fit P x)

theorem pairTests_length (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (P : SampleFactorial.PoolLayout b 21) :
    (A.nativePairTests t0 B B0 fit P).length≤b*b := by
  unfold nativePairTests
  rw [List.length_flatMap]
  have h := DegreeLedger.sum_map_le (List.finRange b)
    (fun x => (((List.finRange b).filter (fun y => decide (x≠y))).map (A.nativePairTest t0 B B0 fit P x)).length)
    (fun _ => b) (fun x _ => by simpa only [List.length_map,List.length_finRange] using
      (List.length_filter_le (p:=fun y => decide (x≠y)) (List.finRange b)))
  rw [DegreeLedger.sum_map_const,List.length_finRange] at h
  exact h

theorem pair_test_member (t0 : 0<exactMean F) (B : Rat) (B0 : 0≤B)
    (fit : (C.threshold:Rat)/exactMean F≤B) (P : SampleFactorial.PoolLayout b 21)
    (x y : Fin b) (ne : x≠y) :
    A.nativePairTest t0 B B0 fit P x y∈A.nativePairTests t0 B B0 fit P :=
  List.mem_flatMap.mpr ⟨x,List.mem_finRange _,
    List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ne⟩,rfl⟩⟩

/-- A paid pair score on a non-stopped path is exactly the normalized
true sum over ordinary placements whose guest masks the second host.
Every term is evaluated at the final physical position of its
original labelled core vertex. -/
theorem paid_pair_is_physical
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {stop : Ledger F 3→Bool}
    {S E : Ledger F 3} {L : List (Task F 21 3)} {tr : List (Fin b)} {v : Rat}
    (x y : Fin b)
    (paid : Program.Paid (P:=P) (mode:=mode) (stop:=stop) (A.ordinaryPairRead P x y) S L tr E v)
    (alive : stop E=false) :
    v=(A.goodBook E L (fun s => A.ordinaryFlag s && P.mask s.read.guest y) x:Rat)/exactMean F := by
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
    let used := A.goodBook E L (fun s => A.ordinaryFlag s && P.mask s.read.guest y) x
    have book : A.goodBook E (s::L) (fun s => A.ordinaryFlag s && P.mask s.read.guest y) x=
       (if (A.ordinaryFlag s && P.mask s.read.guest y) && A.goodFlagNative s && decide (a.val=x) then
          tipCount (F s.read.guest) s.original else 0)+used := by
      unfold goodBook mass
      rw [List.map_cons,List.sum_cons,addr]
      rfl
    rw [book,Rat.natCast_add]
    dsimp only [used]
    simp only [Rat.div_def,Rat.add_mul]
    by_cases same : a.val=x
    · cases mark : P.mask s.read.guest y
      · simp [ordinaryPairRead,same,mark,Rat.zero_mul,Rat.zero_add]
      · by_cases chosen : A.ordinaryFlag s=true
        · have ord : s.original∈A.ordinarySites s.read.guest := of_decide_eq_true chosen
          have g : A.goodFlagNative s=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).2
          simp [ordinaryPairRead,normalizedOrdinary,same,mark,chosen,g,Rat.div_def]
        · have no := Bool.eq_false_iff.mpr chosen
          simp [ordinaryPairRead,normalizedOrdinary,same,mark,no,Rat.zero_mul,Rat.zero_add]
    · simp [ordinaryPairRead,same,Rat.zero_mul,Rat.zero_add]

/-- A final live nonseed site was planted inside its own (time
independent) mask; later edge reservation does not move its host. -/
theorem actual_placement_mask {p r : Nat} {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
    {S E : Ledger F r} {L : List (Task F p r)} {labels : List (Fin b)}
    (run : Trace P mode S L labels E) (i : Fin b) (u : Fin (F i).order)
    (live : u∈E.block.live i) (newly : u∉S.block.live i) :
    P.mask i ((E.block.placement i).image u)=true := by
  induction run with
  | done => contradiction
  | step S t L ok a labels D tail ih =>
    let step := (one P mode S t ok a).recorded
    by_cases prev : u∈step.next.live i
    · by_cases same : t.read.guest=i
      · subst i
        have atSite := (List.mem_cons.mp (step.liveHere ▸ prev)).resolve_right newly
        subst u
        let mid := next P mode S t ok a
        have kept := (tail.keeps_original t.read.guest t.original
          (show t.original∈mid.block.live t.read.guest from prev)).2
        rw [kept,show (mid.block.placement t.read.guest).image t.original=a.val from step.newImage]
        exact (Bool.and_eq_true_iff.mp (option_in_mask P mode S t a.val a.property)).2
      · exact False.elim (newly ((step.liveAway i (fun h => same h.symm)) ▸ prev))
    · exact ih live prev

theorem core_pair_le_mask_pair
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace (postLayout b large mask) (.owners C.owners) (A.carriedLedger ip X) L pt E)
    (x y : Fin b) :
    A.goodBook E L (fun s => A.ordinaryFlag s && decide (y∈E.block.occupied s.read.guest)) x≤
    A.goodBook E L (fun s => A.ordinaryFlag s && mask s.read.guest y) x := by
  unfold goodBook
  apply mass_monotone
  intro s _
  by_cases h : (A.ordinaryFlag s && decide (y∈E.block.occupied s.read.guest) &&
        A.goodFlagNative s && decide ((E.block.placement s.read.guest).image s.original=x))=true
  · rw [ite_eq_left h]
    have comp := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    have br := Bool.and_eq_true_iff.mp comp.1
    have ord : s.original∈A.ordinarySites s.read.guest := of_decide_eq_true br.1
    have own := (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ord).2).1).1
    obtain ⟨u,found,atY⟩ := List.mem_map.mp (of_decide_eq_true br.2)
    have initialEmpty := C.labels.initial_other C.design C.supply s.read.guest own
    have notSeed : u∉C.initial.live s.read.guest := by
      change u∉(C.labels.initial C.design C.supply).live s.read.guest
      rw [initialEmpty]
      exact List.not_mem_nil
    have m : mask s.read.guest y=true := by
      by_cases earlier : u∈X.block.live s.read.guest
      · have m := actual_placement_mask sample s.read.guest u earlier notSeed
        have atX := (post.keeps_original s.read.guest u earlier).2
        change (E.block.placement s.read.guest).image u=(X.block.placement s.read.guest).image u at atX
        change mask s.read.guest ((X.block.placement s.read.guest).image u)=true at m
        rw [←atX,atY] at m
        exact m
      · have m := actual_placement_mask post s.read.guest u found earlier
        change mask s.read.guest ((E.block.placement s.read.guest).image u)=true at m
        rwa [atY] at m
    have g := comp.2
    have add := (Bool.and_eq_true_iff.mp h).2
    simp [br.1,m,g,add]
  · rw [ite_eq_right h]
    exact Nat.zero_le _


/-- Select a single non-stopped native tiny trajectory satisfying
all distinct ordered physical pair bounds. The result counts each
ordinary tip only when the second host is in its guest's actual
final core, and applies to the very same completely placed core
embedding. -/
theorem compiled_native_no_stop_pairs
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
    (N K : Nat) (z : Rat) (z0 : 0<z) (z1 : z≤1)
    (size : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (many : (4:Rat)*((b+b*b:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ word,D.run.Reached word ∧ A.nativeStop ip true (D.walk.realized word)=false ∧
      (∀ i,((D.walk.realized word).block.live i).Perm (F i).coreLabels) ∧
      ∀ x y : Fin b,x≠y→
        (A.goodBook (D.walk.realized word) (A.postTasks ip)
          (fun s => A.ordinaryFlag s && decide (y∈(D.walk.realized word).block.occupied s.read.guest)) x:Rat)<
            ((3:Rat)/1000+z)*exactMean F := by
  let P := postLayout b large mask
  let test := A.nativePairTest t0 B B0 fit P
  let tests := A.nativePairTests t0 B B0 fit P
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
    obtain ⟨x,_,ey⟩ := List.mem_flatMap.mp em
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp ey
    exact Rat.le_trans (forecast word reaches x y (of_decide_eq_true (List.mem_filter.mp ym).2)) (by decide +kernel)
  have ordered : tests.length≤b*b := A.pairTests_length t0 B B0 fit P
  have n := Rat.natCast_le_natCast.mpr (Nat.add_le_add_left ordered b)
  have card : (4:Rat)*((b+tests.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K := by
    exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left n (by decide +kernel))) many
  obtain ⟨word,reach,safe,finish,answers⟩ := A.compiled_native_no_stop ip large mask sample dummy H t0 T0 big
    ρtiny sizes upper core tip initialBad micro d d0 check small room acc mean D B B0 fit tests N K z z0 z1
    size tiny further card
  let E := D.walk.realized word
  refine ⟨word,reach,safe,finish,?_⟩
  intro x y ne
  obtain ⟨cost,paid,error⟩ := answers (test x y) (A.pair_test_member t0 B B0 fit P x y ne)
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


/-- The paper's 0.10t exceptional-arc test never fires on the
selected tiny endpoint, taking the same deviation z at most 0.09. -/
theorem tiny_ordinary_no_exceptional (E : Ledger F 3) (x y : Fin b) (z : Rat)
    (t0 : 0<exactMean F) (small : z≤(9:Rat)/100)
    (h : (A.goodBook E (A.postTasks ip)
          (fun s => A.ordinaryFlag s && decide (y∈E.block.occupied s.read.guest)) x:Rat)<
            ((3:Rat)/1000+z)*exactMean F) :
    ¬(1:Rat)/10*exactMean F≤
      (A.goodBook E (A.postTasks ip)
        (fun s => A.ordinaryFlag s && decide (y∈E.block.occupied s.read.guest)) x:Rat) := by
  have fee := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt t0)
  grind

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
