module
public import BHPT.SmallCoreDiffusePostCarry
public import BHPT.SmallCoreDiffuseSchedule
public import BHPT.SmallCoreDiffuseBalance

@[expose] public section

/-! An actual sample trajectory can obey all three later bad guards,
without changing the admissible menu at nonzero sample reads.
Zero-weight virtual rows redirect to a paid original host; their
physical labels are retained separately, not misidentified with the
virtual draws. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted.Hybrid.TinyTape
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}

variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {Q : SampleFactorial.PoolLayout b 21} {mode : Mode b}
variable {S E : Ledger F 3} {L : List (Task F 21 3)} {xs : List (Fin b)}

private theorem native_booked (sub : L⊆A.tasks) : A.Native ip (L.map (A.bookedTask ip)) := by
  intro t tm
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp tm
  obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp (sub sm)
  exact ⟨i,u,(order_iff _ _ _ _).mpr (A.prefix_core i u um),rfl⟩

private theorem booked_ids (L : List (Task F 21 3)) :
    (L.map (A.bookedTask ip)).map PrefixBills.id=L.map PrefixBills.id := by
  rw [List.map_map]
  rfl

noncomputable def samplePrefixBank (X : Ledger F 3) (W : List (Task F 21 3)) : Bank 3 b :=
  bookAt X.block (W.map (A.bookedTask ip))

private theorem prefix_guard_count (run : Trace Q mode S L xs E) (sub : L⊆A.tasks)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) (i : Fin b) (u : Fin (F i).order) :
    let step := A.postTask ip i u
    ((LoadCaps.guard (A.samplePrefixBank ip E L) step.active step.cap).length:Rat)≤(b:Rat)/1000000 := by
  have nd := PrefixBills.ids_nodup run
  rw [←A.booked_ids ip L] at nd
  obtain ⟨D,P,W⟩ := A.post_bills_of_ids ip nd (A.native_booked ip sub) t0 T0 r0 sizes upper core
  apply A.post_guard_loss_of_bills ip _ t0 T0 r0 _ _ _ i u
  · rwa [samplePrefixBank,total_bookAt]
  · rwa [samplePrefixBank,total_bookAt]
  · rwa [samplePrefixBank,total_bookAt]

/-- There is a paid physical host in the old sample menu even with
all three true bad exclusions. This does not assert that *every*
old label remains a valid physical host on a zero-weight row. -/
theorem sample_guarded_pick (run : Trace Q mode S L xs E) (sub : L⊆A.tasks)
    (t0 : 0<exactMean F) (T0 : 0<T) (r0 : 0<R)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T) (b0 : 0<b)
    (i : Fin b) (u : Fin (F i).order) (ok : ready Q mode E (A.task i u))
    (sized : b≤22*Q.poolSize (A.pool i u))
    (denom : Q.minDenom (A.pool i u)=sampleDenom ((1:Rat)/1000) (Q.poolSize (A.pool i u))) :
    let step := A.postTask ip i u
    ∃ a : {x // x∈options Q mode E (A.task i u)},
      a.val∉LoadCaps.guard (A.samplePrefixBank ip E L) step.active step.cap := by
  let q := Q.poolSize (A.pool i u)
  let O := options Q mode E (A.task i u)
  let p := A.postTask ip i u
  let G := LoadCaps.guard (A.samplePrefixBank ip E L) p.active p.cap
  have fees := A.prefix_guard_count ip run sub t0 T0 r0 sizes upper core i u
  change (G.length:Rat)≤(b:Rat)/1000000 at fees
  have nd := options_nodup Q mode E (A.task i u)
  have slots := ok.2
  change Q.minDenom (A.pool i u)≤O.length at slots
  rw [denom] at slots
  have floor := Rat.le_trans (sample_denom_true ((1:Rat)/1000) (by decide +kernel) q)
    (Rat.natCast_le_natCast.mpr slots)
  have ql := Rat.natCast_le_natCast.mpr sized
  push_cast at ql
  change (b:Rat)≤22*(q:Rat) at ql
  have bp := Rat.natCast_pos.mpr b0
  have wanted : G.length<O.length := by
    apply Rat.natCast_lt_natCast.mp
    grind
  by_cases found : ∃ a : {x // x∈O},a.val∉G
  · exact found
  · have inclusion : O⊆G := by
      intro v vm
      by_cases g : v∈G
      · exact g
      · exact False.elim (found ⟨⟨v,vm⟩,g⟩)
    have opposite := nd.length_le_of_subset inclusion
    change O.length≤G.length at opposite
    omega

def SampleLocalCaps (B : Bank 3 b) : Prop :=
  ∀ x, (B 0 x≤10000000*T+T) ∧
    (B 1 x≤floorCap (10000000*exactMean F)+floorCap ((101:Rat)/100*exactMean F)) ∧
    (B 2 x≤floorCap (10000000*exactMean F/(R:Rat)^4)+floorCap (2*ρ*exactMean F))

private theorem local_sample_charge_jump (i : Fin b) (u : Fin (F i).order)
    (sz : 2≤(F i).size) (up : ((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (co : (F i).coreCount≤T) (coU : u∈(F i).coreLabels)
    (tip : (tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    let step := A.postTask ip i u
    step.increment 0≤T ∧
    step.increment 1≤floorCap ((101:Rat)/100*exactMean F) ∧
    step.increment 2≤floorCap (2*ρ*exactMean F) := by
  have ran (n : Nat) (s : Rat) (h : (n:Rat)≤s) : n≤floorCap s := by
    have f : (n:Int)≤s.floor := Rat.le_floor_iff.mpr h
    unfold floorCap
    omega
  have cnt := (F i).core_edge_count coU
  have v0 : (F i).coreGraph.degree u≤T :=
    Nat.le_trans (List.length_filter_le _ _) (by omega)
  have f := future_weight_total (F i) (A.root i) (C.initial.live i) [u] (by simp)
  change futureWeight (F i) (A.root i) (C.initial.live i) u+0≤_ at f
  rw [Rat.add_zero,futureWeight,rowMass_nat] at f
  have w := tip_partition (F i) sz
  have m : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
  have v1 := ran _ _ (Rat.le_trans f (Rat.le_trans (Rat.natCast_le_natCast.mpr m) up))
  have v2 := ran _ _ tip
  have a : (1:Fin 3)≠0 := by decide
  have d : (2:Fin 3)≠0 := by decide
  have e : (2:Fin 3)≠1 := by decide
  cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
  · simpa [postTask,h,a,d,e] using And.intro v0 (And.intro v1 v2)
  · simp [postTask,h]

private theorem sample_pressure_updated (B : Bank 3 b) (i : Fin b) (u : Fin (F i).order)
    (a : Fin b) (before : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) B)
    (paid : a∉LoadCaps.guard B (A.postTask ip i u).active (A.postTask ip i u).cap)
    (sz : 2≤(F i).size) (up : ((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (co : (F i).coreCount≤T) (coU : u∈(F i).coreLabels)
    (tip : (tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (updated B a (A.postTask ip i u).increment) := by
  let s := A.postTask ip i u
  have c := A.local_sample_charge_jump ip i u sz up co coU tip
  intro x
  by_cases e : x=a
  · subst x
    simp only [selected_increment]
    have hs : ∀ j∈s.active, B j a≤s.cap j := fun j jm =>
      Nat.le_of_not_gt (fun h => paid ((guard_iff _ _ _ _).mpr ⟨j,jm,h⟩))
    have a1 : (1:Fin 3)≠0 := by decide
    have d2 : (2:Fin 3)≠0 := by decide
    have e2 : (2:Fin 3)≠1 := by decide
    cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
    · have p0 := hs 0 (by simp [s,postTask,h])
      have p1 := hs 1 (by simp [s,postTask,h])
      have p2 := hs 2 (by simp [s,postTask,h])
      simp only [s,postTask,a1,d2,e2, ↓reduceIte] at p0 p1 p2
      exact ⟨Nat.add_le_add p0 c.1,Nat.add_le_add p1 c.2.1,Nat.add_le_add p2 c.2.2⟩
    · simpa [postTask,h] using before a
  · simpa [updated,e] using before x

private theorem bookAt_unchanged {B D : State F} (keep : B.KeepsOriginal D)
    (V : List (Task F 21 3)) (live : ∀ s∈V,s.original∈B.live s.read.guest) :
    bookAt D V=bookAt B V := by
  induction V with
  | nil => rfl
  | cons s L ih =>
    rw [bookAt,bookAt,ih (fun s sm => live s (List.mem_cons_of_mem _ sm)),
      (keep _ _ (live s List.mem_cons_self)).2]

private theorem bookAt_append_one (D : State F) (V : List (Task F 21 3)) (s : Task F 21 3) :
    bookAt D (V++[s])=updated (bookAt D V) ((D.placement s.read.guest).image s.original) s.increment := by
  funext j x
  induction V with
  | nil => rfl
  | cons z L ih =>
    simp only [List.cons_append,bookAt,updated]
    change (bookAt D (L++[s])) j x+_ = _
    rw [ih]
    simp only [updated]
    omega

private theorem prefixBank_updated (run : Trace Q mode S L xs E)
    (s : Task F 21 3) (ok : ready Q mode E s) (a : {x // x∈options Q mode E s}) :
    let D := next Q mode E s ok a
    A.samplePrefixBank ip D (L++[s])=updated (A.samplePrefixBank ip E L) a.val (A.bookedTask ip s).increment := by
  let record := (one Q mode E s ok a).recorded
  let D := next Q mode E s ok a
  change bookAt D.block ((L++[s]).map (A.bookedTask ip))=_
  rw [List.map_append,List.map_singleton,bookAt_append_one]
  have saved := bookAt_unchanged record.keepsOriginal (L.map (A.bookedTask ip)) (fun t tm => by
    obtain ⟨z,zm,rfl⟩ := List.mem_map.mp tm
    exact run_task_live run z zm)
  have newest : (D.block.placement (A.bookedTask ip s).read.guest).image (A.bookedTask ip s).original=a.val :=
    record.newImage
  change bookAt D.block _=_ at saved
  rw [newest,saved]
  rfl

/-- Zero-weight virtual labels may be redirected; every positive
sample observation uses the identical physical host. -/
def ReadAgreement : List (Task F 21 3)→List (Fin b)→List (Fin b)→Prop
  | [],[],[] => True
  | s::L,x::xs,y::ys => (s.read.weight≠0→x=y) ∧ ReadAgreement L xs ys
  | _,_,_ => False

private theorem trace_append_sample
    {M : Mode b} {Start Mid End : Ledger F 3}
    {L K : List (Task F 21 3)} {xs ys : List (Fin b)}
    (old : Trace Q M Start L xs Mid) (new : Trace Q M Mid K ys End) :
    Trace Q M Start (L++K) (xs++ys) End := by
  induction old with
  | done => exact new
  | step S task rest ro selected x finish tail ih =>
    exact .step S task (rest++K) ro selected (x++ys) End (ih new)

/-- One virtual sample process keeping the original rows and the
moment-read interface, with a genuinely guarded corresponding
physical sample trajectory. Only zero-weight labels may be redirected.
The collected cap bounds concern that very trajectory's carried bank. -/
theorem realize_guarded_sample (Q : SampleFactorial.PoolLayout b 21)
    (t0 : 0<exactMean F) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000) (b0 : 0<b)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ j,(F j).coreCount≤T)
    (tip : ∀ j v,v∈(F j).coreLabels→(tipCount (F j) v:Rat)≤2*ρ*exactMean F)
    (sized : ∀ j,b≤22*Q.poolSize j)
    (micro : ∀ j,1000*R^100*T≤Q.poolSize j)
    (denom : ∀ j,Q.minDenom j=sampleDenom ((1:Rat)/1000) (Q.poolSize j))
    (mask : ∀ s∈A.tasks,(199:Rat)/200*((1:Rat)/1000)*(Q.poolSize s.read.pool:Rat)≤
        ((s.base Q).length:Rat)) :
    let start : Ledger F 3 := ⟨C.initial,fun _ _ => 0⟩
    ∃ run : ForestRun b A.tasks.length,
      SampleFactorial.actualLayout Q run (A.tasks.map Task.read) ∧
        ∀ virtual,run.Reached virtual→∃ physical E,
          Trace Q (.owners C.owners) start A.tasks physical E ∧
          ReadAgreement A.tasks virtual physical ∧
          SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip E).usage := by
  let start : Ledger F 3 := ⟨C.initial,fun _ _ => 0⟩
  let M : Mode b := .owners C.owners
  have stepper (L : List (Task F 21 3)) :
      ∀ (P : List (Task F 21 3)) (hL : A.tasks=P++L) (history : List (Fin b)) (X : Ledger F 3),
        Trace Q M start P history X→
        SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.samplePrefixBank ip X P)→
        ∃ run : ForestRun b L.length,SampleFactorial.actualLayout Q run (L.map Task.read) ∧
          ∀ virtual,run.Reached virtual→∃ physical E,
            Trace Q M X L physical E ∧ ReadAgreement L virtual physical ∧
            SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip E).usage := by
    induction L with
    | nil =>
      intro P hL history X old caps
      refine ⟨.finished,trivial,?_⟩
      intro virtual reach
      cases reach
      have all : A.tasks=P := by simpa using hL
      exact ⟨[],X,.done X,trivial,by simpa only [samplePrefixBank,carriedLedger,sampleBills,all] using caps⟩
    | cons s tail ih =>
      intro P eq history X hist caps
      have here : s∈A.tasks := eq ▸ List.mem_append_right P List.mem_cons_self
      obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp here
      let s := A.task i u
      let O := options Q M X s
      let B := A.samplePrefixBank ip X P
      let p := A.postTask ip i u
      let G := LoadCaps.guard B p.active p.cap
      have sub : P⊆A.tasks := fun _ sm => eq ▸ List.mem_append_left _ sm
      have ready := A.scheduled_next_mask i u eq hist t0 big T0 ρtiny core tip
        (sized _) (micro _) (denom _) (mask _ here)
      have paid := A.sample_guarded_pick ip hist sub t0 T0 (show 0<R by omega)
        sizes upper core b0 i u ready (sized _) (denom _)
      let physical (a : {x // x∈O}) : {x // x∈O} :=
        if a.val∈G then Classical.choose paid else a
      have safe (a : {x // x∈O}) : (physical a).val∉G := by
        unfold physical
        split
        · exact Classical.choose_spec paid
        · assumption
      have matchPositive (a : {x // x∈O}) (nz : s.read.weight≠0) : a.val=(physical a).val := by
        have clean : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u=true := by
          cases h : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
          · exact False.elim (nz (by simp [s,task,sampleTask,read,h]))
          · rfl
        have no : a.val∉G := by simp [G,p,postTask,clean,LoadCaps.guard]
        simp [physical,no]
      have branch (a : {x // x∈O}) :
          ∃ run : ForestRun b tail.length,SampleFactorial.actualLayout Q run (tail.map Task.read) ∧
            ∀ virtual,run.Reached virtual→∃ physical' E,
              Trace Q M (next Q M X s ready (physical a)) tail physical' E ∧
              ReadAgreement tail virtual physical' ∧
              SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip E).usage := by
        let Y := next Q M X s ready (physical a)
        apply ih (P++[s]) (by simpa only [List.append_assoc,List.singleton_append] using eq)
          (history++[(physical a).val]) Y
        · exact trace_append_sample hist (.step X s [] ready (physical a) [] Y (.done _))
        · rw [A.prefixBank_updated ip hist s ready (physical a)]
          have hc := (A.prefix_core i u um).1
          exact A.sample_pressure_updated ip B i u (physical a).val caps (safe a)
            (sizes i) (upper i) (core i) hc (tip i u hc)
      let children := fun a => Classical.choose (branch a)
      let positive := Nat.lt_of_lt_of_le (Q.pos s.read.pool) ready.2
      refine ⟨.draw O positive (options_nodup Q M X s) children,⟨ready.2,option_in_mask Q M X s,
        fun a => (Classical.choose_spec (branch a)).1⟩,?_⟩
      intro virtual reach
      cases reach with
      | @step _ _ _ _ _ a v inside =>
        obtain ⟨phys,E,trace,agree,cap⟩ := (Classical.choose_spec (branch a)).2 v inside
        exact ⟨(physical a).val::phys,E,.step X s tail ready (physical a) phys E trace,
          ⟨matchPositive a,agree⟩,cap⟩
  apply stepper A.tasks [] rfl [] start (.done _)
  intro x
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem ReadAgreement.hits {L : List (Task F 21 3)} {virtual physical : List (Fin b)}
    (same : ReadAgreement L virtual physical) (f : SampleFactorial.Site b 21→SampleFactorial.Site b 21)
    (zero : ∀ s,s.weight=0→(f s).weight=0) (I Y : List (Fin b)) :
    SampleFactorial.originalHits (L.map (fun s => f s.read)) virtual I Y=
      SampleFactorial.originalHits (L.map (fun s => f s.read)) physical I Y := by
  induction L generalizing virtual physical with
  | nil => simp [SampleFactorial.originalHits]
  | cons s L ih =>
    cases virtual with
    | nil => exact False.elim same
    | cons v virtual =>
      cases physical with
      | nil => exact False.elim same
      | cons p physical =>
        obtain ⟨atHead,atTail⟩ := (show (s.read.weight≠0→v=p) ∧ ReadAgreement L virtual physical from same)
        have tails := ih atTail
        simp only [List.map_cons,SampleFactorial.originalHits,List.zip_cons_cons,List.map_cons] at tails ⊢
        rw [tails]
        by_cases e : s.read.weight=0
        · simp [zero _ e]
        · rw [atHead e]

open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells

/-- The checked expanding sample ends at a physical ledger with all
three local bad caps already paid. The old expansion estimate is
unchanged, because zero-weight redirects preserve the whole hit list
exactly for every cut, not only its mean. -/
theorem guarded_diffuse_sample_rank
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρfew : ρ≤sampleAlpha/1000000) (large : 1000000≤b)
    (T0 : 0<T) (big : 1000000≤R)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (mass : ∀ i,sampleAlpha*exactMean F≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*exactMean F)
    (n Q d k : Nat) (Q0 : 0<Q) (d0 : 200000≤d)
    (order : originalGrowingOrder (22*d) Q≤n) (cells : 2*(n/(2*Q))≤22*b)
    (rank : k≤8*(n.log2.log2+2)) (W : Fin 21→WeightBook b)
    (ζ : Rat) (ζ0 : 0≤ζ) (smallζ : ζ≤sigma/1000000000)
    (room : ∀ j : Fin 21,(44:Rat)≤ζ*ζ*(cellSize b j:Rat))
    (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (bal : ∀ i j,SampleFactorial.siteMass (A.scaledReads ρ0) i j≤
        (1001:Rat)/1000*expansionMass ρ*(cellSize b j:Rat)/(b:Rat)) :
    ∃ ω∈Coins.outcomes (tape b b),
      (∀ j,(CyclicCells.pool b (by omega) W j).Checked sigma (slack (cellSize b j) d) (project ω)) ∧
      (∀ I : List (Fin b),I.length=k→I.Nodup→MaskCoins.Wide.commonCount I (project ω)≤2*(b:Rat)*sigma^k) ∧
      ∃ xs E,
        Trace (layout b (by omega) (project ω)) (.owners C.owners)
          (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E ∧
        SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip E).usage ∧
        ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
          (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
          (SampleFactorial.originalHits (A.scaledReads ρ0) xs I (SampleFactorial.complementary Y)).sum := by
  have ρlim : ρ≤(1:Rat)/2000 := Rat.le_trans ρfew (by decide +kernel)
  have L : 462≤b := by omega
  obtain ⟨ω,live,checked,small,lf,rect,inter⟩ :=
    exact_diffuse_mask_layout b n Q d k L Q0 (by omega) order cells rank W ζ ζ0 room eps
  let P := layout b L (project ω)
  have size (j : Fin 21) : P.poolSize j=cellSize b j := pool_exact L _ j
  have enough (s : Task F 21 3) :
      (199:Rat)/200*((1:Rat)/1000)*(P.poolSize s.read.pool:Rat)≤((s.base P).length:Rat) := by
    rw [size]
    change (199:Rat)/200*sigma*(cellSize b s.read.pool:Rat)≤
      ((s.base (postLayout b L (project ω))).length:Rat)
    apply base_mask_floor L (project ω) W s _ (checked s.read.pool)
    let q := cellSize b s.read.pool
    change (q:Rat)/(d:Rat)≤(1:Rat)/200*sigma*(q:Rat)
    have dp : 0<(d:Rat) := Rat.natCast_pos.mpr (by omega)
    have dd : (200000:Rat)≤(d:Rat) := Rat.natCast_le_natCast.mpr d0
    have coef : (0:Rat)≤(1:Rat)/200*sigma*(q:Rat) :=
      Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg
    have fee := Rat.mul_le_mul_of_nonneg_left dd coef
    apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
    have sc : (1:Rat)/200*sigma=(200000:Rat)⁻¹ := by decide +kernel
    rw [sc] at fee ⊢
    have eqQ : (200000:Rat)⁻¹*(q:Rat)*200000=(q:Rat) := by
      rw [Rat.mul_comm ((200000:Rat)⁻¹) (q:Rat),Rat.mul_assoc,Rat.inv_mul_cancel _ (by decide +kernel),Rat.mul_one]
    rw [eqQ] at fee
    exact fee
  obtain ⟨run,virtual,paid⟩ := A.realize_guarded_sample ip P t0 big T0 ρlim (by omega)
    sizes upper coreCap tip (fun j => by rw [size]; exact cell_balanced b L j)
    (fun j => by rw [size]; exact micro j)
    (fun j => by rw [size]; rfl) (fun s _ => enough s)
  have ρexp : ρ≤sampleAlpha/5120 := Rat.le_trans ρfew (by decide +kernel)
  have orig (i : Fin b) := mass i
  obtain ⟨vs,hit,expands⟩ := A.expansion_from_native_cell_budget ρ0 t0 ρexp tip orig _ run virtual sigma ζ
    (by decide +kernel) ζ0 smallζ (by omega) small lf
    (fun i j => by rw [size]; exact bal i j) rect
  obtain ⟨xs,E,tr,sync,cap⟩ := paid vs hit
  refine ⟨ω,live,checked,inter,xs,E,tr,cap,?_⟩
  intro I Y hI hY eq sm
  let r : SampleFactorial.Site b 21→SampleFactorial.Site b 21 := scaleSite (2*ρ) (Rat.mul_pos (by decide +kernel) ρ0)
  have zero (s : SampleFactorial.Site b 21) (h : s.weight=0) : (r s).weight=0 := by
    change min (1:Rat) (s.weight/(2*ρ))=0
    rw [h,Rat.div_def,Rat.zero_mul,Rat.min_def]
    decide +kernel
  have e := sync.hits r zero I (SampleFactorial.complementary Y)
  simp only [scaledReads,List.map_map,Function.comp_def] at expands
  simp only [scaledReads,List.map_map,Function.comp_def]
  dsimp only [r] at e
  rw [←e]
  exact expands I Y hI hY eq sm

theorem guarded_diffuse_sample_checked
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρfew : ρ≤sampleAlpha/1000000) (large : 1000000≤b)
    (T0 : 0<T) (big : 1000000≤R)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (mass : ∀ i,sampleAlpha*exactMean F≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*exactMean F)
    (n Q d k : Nat) (Q0 : 0<Q) (d0 : 200000≤d)
    (order : originalGrowingOrder (22*d) Q≤n) (cells : 2*(n/(2*Q))≤22*b)
    (rank : k≤8*(n.log2.log2+2)) (W : Fin 21→WeightBook b)
    (ζ : Rat) (ζ0 : 0≤ζ) (smallζ : ζ≤sigma/1000000000)
    (room : ∀ j : Fin 21,(44:Rat)≤ζ*ζ*(cellSize b j:Rat))
    (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (micro : ∀ j,1000*R^100*T≤cellSize b j)
    (bal : ∀ i j,SampleFactorial.siteMass (A.scaledReads ρ0) i j≤
        (1001:Rat)/1000*expansionMass ρ*(cellSize b j:Rat)/(b:Rat)) :
    ∃ ω∈Coins.outcomes (tape b b),
      (∀ j,(CyclicCells.pool b (by omega) W j).Checked sigma (slack (cellSize b j) d) (project ω)) ∧
      ∃ xs E,
        Trace (layout b (by omega) (project ω)) (.owners C.owners)
          (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E ∧
        SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip E).usage ∧
        ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
          (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
          (SampleFactorial.originalHits (A.scaledReads ρ0) xs I (SampleFactorial.complementary Y)).sum := by
  obtain ⟨ω,live,check,_,paid⟩ := A.guarded_diffuse_sample_rank ip t0 ρ0 ρfew large T0 big
    sizes upper coreCap tip mass n Q d k Q0 d0 order cells rank W ζ ζ0 smallζ room eps micro bal
  exact ⟨ω,live,check,paid⟩

theorem guarded_diffuse_sample_expands
    (t0 : 0<exactMean F) (ρ0 : 0<ρ) (ρfew : ρ≤sampleAlpha/1000000) (large : 1000000≤b)
    (T0 : 0<T) (big : 1000000≤R)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (mass : ∀ i,sampleAlpha*exactMean F≤rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat)) ∧
      rowMass (A.goodList i) (fun u => (tipCount (F i) u:Rat))<(sampleAlpha+2*ρ)*exactMean F)
    (n Q d k : Nat) (Q0 : 0<Q) (d0 : 200000≤d)
    (order : originalGrowingOrder (22*d) Q≤n) (cells : 2*(n/(2*Q))≤22*b)
    (rank : k≤8*(n.log2.log2+2)) (W : Fin 21→WeightBook b)
    (ζ : Rat) (ζ0 : 0≤ζ) (smallζ : ζ≤sigma/1000000000)
    (room : ∀ j : Fin 21,(44:Rat)≤ζ*ζ*(cellSize b j:Rat))
    (eps : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (micro : ∀ j,1000*R^100*T≤cellSize b j) :
    ∃ B : Plan C 21 T R,B.goodList=A.goodList ∧
      ∃ ω∈Coins.outcomes (tape b b),∃ xs E,
        Trace (layout b (by omega) (project ω)) (.owners C.owners)
          (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) B.tasks xs E ∧
        SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (B.carriedLedger ip E).usage ∧
        ∀ (I Y : List (Fin b)),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
          (1:Rat)/5*expansionMass ρ*(I.length:Rat)≤
          (SampleFactorial.originalHits (B.scaledReads ρ0) xs I (SampleFactorial.complementary Y)).sum := by

  obtain ⟨B,same,bal⟩ := A.balanced_scaled_cells t0 ρ0 ρfew large tip (fun i => (mass i).2)
  rw [←same] at mass
  obtain ⟨ω,live,_,pay⟩ := B.guarded_diffuse_sample_checked ip t0 ρ0 ρfew large T0 big
    sizes upper coreCap tip mass n Q d k Q0 d0 order cells rank W ζ ζ0 smallζ room eps micro bal
  exact ⟨B,same,ω,live,pay⟩

/-- Both the chosen expanding sample and the accepted later
placements satisfy the very same local caps, with no restart. -/
theorem local_caps_after_handover {X E : Ledger F 3} {L : List (Task F 21 3)}
    {xs : List (Fin b)} (run : Trace Q mode (A.carriedLedger ip X) L xs E)
    (actual : A.Native ip L)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (start : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage) :
    SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) E.usage :=
  A.post_local_caps ip run actual sizes upper core tip start

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
