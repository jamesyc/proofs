module
public import BHPT.SmallCoreDiffuseCompensatedSpread
public import BHPT.SmallCoreDiffuseGuardedSample

@[expose] public section

/-! Tiny diffuse blocks: realize the schedule, both type assignments,
mask, sample, measured tilt, no-stop word, and all internal payments
at once. No externally supplied distribution or favorable trajectory. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}

structure BlockStock (F : Family b) (ρ : Rat) (T R : Nat) : Prop where
  t0 : 0<exactMean F
  ρ0 : 0<ρ
  ρfew : ρ≤sampleAlpha/1000000
  large : 1000000≤b
  T0 : 0<T
  Tsmall : (T:Rat)≤exactMean F/1000
  big : 1000000≤R
  sizes : ∀ i,2≤(F i).size
  near : ∀ i,(99:Rat)/100*exactMean F≤((F i).size:Rat) ∧
    ((F i).size:Rat)≤(101:Rat)/100*exactMean F
  core : ∀ i,(F i).coreCount≤T
  tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F
  within : (b:Rat)≤(5:Rat)/100*exactMean F

theorem BlockStock.two (s : BlockStock F ρ T R) (i : Fin b) : 2≤(F i).coreCount := by
  obtain ⟨x,xc⟩ := core_root (F i) (s.sizes i)
  have e := (F i).core_edge_count xc
  by_cases h : 2≤(F i).coreCount
  · exact h
  have tiny : (F i).coreCount=1 := by omega
  have edge : (F i).coreGraph.edges.length=0 := by omega
  have tot := tip_partition (F i) (s.sizes i)
  rw [edge,Nat.add_zero] at tot
  have cap := rowMass_le (F i).coreLabels (w F i) (fun _ => 2*ρ*exactMean F) (s.tip i)
  rw [rowMass_const,show (F i).coreLabels.length=1 from tiny] at cap
  unfold w at cap
  rw [rowMass_nat,tot,Rat.natCast_ofNat,Rat.mul_one] at cap
  have r : ρ≤(1:Rat)/2000 := Rat.le_trans s.ρfew (by decide +kernel)
  have head := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt s.t0)
  have pos := s.t0
  have low := (s.near i).1
  grind

def maskCost (R : Nat) : Rat := outlierScale R*outlierScale R

theorem mask_costs (big : 1000000≤R) (eps : 2904*((d:Rat)⁻¹)≤maskCost R*maskCost R) :
    0≤maskCost R ∧ maskCost R≤sigma/1000000000 ∧
    (∀ q,slack q d≤outlierScale R*(q:Rat)) ∧
    (∀ q,slack q d≤(1:Rat)/200*sigma*(q:Rat)) := by
  let x := outlierScale R
  have pos : 0≤x := Rat.le_of_lt (outlierScale_pos _ big)
  have small : x≤(1:Rat)/10^8 := outlierScale_small _ big
  have upper := Rat.mul_le_mul_of_nonneg_right small pos
  have p : 0≤maskCost R := Rat.mul_nonneg pos pos
  have s : maskCost R≤sigma/1000000000 := by
    change x*x≤(1:Rat)/1000/1000000000
    grind
  have u : maskCost R≤1 := Rat.le_trans s (by decide +kernel)
  have more := Rat.mul_le_mul_of_nonneg_right u p
  have low : (d:Rat)⁻¹≤x := by
    rw [Rat.one_mul] at more
    have hh : maskCost R≤x := Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (show x≤1 from Rat.le_trans small (by decide +kernel)) pos)
      (by rw [Rat.one_mul]; exact Rat.le_refl)
    grind
  have a (q : Nat) : slack q d≤x*(q:Rat) := by
    rw [slack,Rat.div_def,Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_right low Rat.natCast_nonneg
  refine ⟨p,s,a,fun q => Rat.le_trans (a q) ?_⟩
  exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans small (by decide +kernel)) Rat.natCast_nonneg

/-- All fields refer to the same original labels and physical ledgers.
The accepted policy is kept, not erased to an arbitrary trace. -/
structure Accepted (C : Prepared F (exactMean F) ρ) (T R d : Nat) (z : Rat) where
  stock : BlockStock F ρ T R
  plan : Plan C 21 T R
  ip : (i : Fin b)→Fin (F i).order→Fin 21
  balanced : ∀ i j,PoolBound (ρ:=ρ) plan.pool i j (plan.goodList i)
  joint : plan.JointPools ip
  mask : Fin b→Fin b→Bool
  check : ∀ j,(CyclicCells.pool b (by have h := stock.large; omega)
      (plan.pairBook ip stock.t0 stock.sizes (fun i => (stock.near i).2)) j).Checked
    sigma (slack (cellSize b j) d) mask
  X : Ledger F 3
  st : List (Fin b)
  sample : Trace (layout b (by have h := stock.large; omega) mask) (.owners C.owners)
    (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) plan.tasks st X
  initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (plan.carriedLedger ip X).usage
  tilt : TiltFamily b
  measured : tilt=plan.selectedTilt ip sample rfl (by have h := stock.large; omega)
    stock.t0 stock.T0 (Rat.le_trans stock.ρfew (by decide +kernel)) stock.core stock.tip joint
  dummy : Fin b
  D : Walk.Certified (P:=postLayout b (by have h := stock.large; omega) mask)
    (m:=.owners C.owners) (a:=dummy) (stop:=plan.nativeStop ip true)
    (policy:=choosePolicy _ _ (plan.nativeKind true) tilt.weight tilt.positive (plan.nativePrice ip X))
    (plan.PolicyInvariant ip (postLayout b (by have h := stock.large; omega) mask) X true)
    (plan.carriedLedger ip X) (plan.postTasks ip)
  word : List (Fin b)
  reach : D.run.Reached word
  safe : plan.nativeStop ip true (D.walk.realized word)=false
  post : Trace (postLayout b (by have h := stock.large; omega) mask) (.owners C.owners)
    (plan.carriedLedger ip X) (plan.postTasks ip) word (D.walk.realized word)
  bounds : plan.OrdinaryBands ip tilt z (D.walk.realized word)
  h : FullCore (D.walk.realized word).block
  paid : List (Copy h.frames × Fin b)
  pay : plan.InternalPaid h paid
structure TinyNumerics (C : Prepared F (exactMean F) ρ) (T R d : Nat) (z : Rat)
    (n Q k N K : Nat) : Prop where
  Q0 : 0<Q
  d0 : 200000≤d
  order : originalGrowingOrder (22*d) Q≤n
  cells : 2*(n/(2*Q))≤22*b
  rank : k≤8*(n.log2.log2+2)
  room : ∀ j : Fin 21,(44:Rat)≤maskCost R*maskCost R*(cellSize b j:Rat)
  eps : 2904*((d:Rat)⁻¹)≤maskCost R*maskCost R
  micro : ∀ j : Fin 21,1000*R^100*T≤cellSize b j
  z0 : 0<z
  zsmall : z≤(1:Rat)/1000
  size : tinyCutoff K z≤N
  tiny : (C.threshold:Rat)/exactMean F≤1/(N.log2:Rat)^3
  many : (4:Rat)*((b+b+b*b:Nat):Rat)+1≤(2:Rat)^Nibble.dyadicOrder N K

/-- One unused weight row suffices to expose a terminal column for
the deterministic type without changing any ordinary tests. -/
def extraBook (W J : Fin 21→WeightBook b) (j : Fin 21) : WeightBook b :=
  ⟨fun g i => if g=0 then (W j).weight g i else (J j).weight g i,
   fun g i => by split; exact (W j).nonneg g i; exact (J j).nonneg g i,
   fun g i => by split; exact (W j).cap g i; exact (J j).cap g i⟩

private theorem primary_checks (P : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
    (t0 : 0<exactMean F) (sizes : ∀ i,2≤(F i).size)
    (up : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F) (J : Fin 21→WeightBook b)
    (L : 462≤b) (mask : Fin b→Fin b→Bool) (d : Nat) (d0 : 200000≤d)
    (pass : ∀ j,(CyclicCells.pool b L (extraBook (P.pairBook ip t0 sizes up) J) j).Checked
      sigma (slack (cellSize b j) d) mask) :
    ∀ j,(CyclicCells.pool b L (P.pairBook ip t0 sizes up) j).Checked
      sigma (slack (cellSize b j) d) mask := by
  intro j
  have e0 : 0≤slack (cellSize b j) d :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt
      (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0<d by omega))))
  refine ⟨(pass j).rows,(pass j).pairs,?_,?_⟩
  · intro g x
    by_cases eq : g=0
    · subst g; exact (pass j).reads 0 x
    · simp only [CyclicCells.pool,totalWeight,columnWeight,pairBook,ite_eq_right eq,Rat.zero_mul,
        rowMass_const,Rat.mul_zero]
      grind
  · intro g x y ne
    by_cases eq : g=0
    · subst g; exact (pass j).joint 0 x y ne
    · simp only [CyclicCells.pool,totalWeight,columnJoint,pairBook,ite_eq_right eq,Rat.zero_mul,
        rowMass_const,Rat.mul_zero,Rat.zero_add]
      exact e0

theorem accepted_of_tiny_with {n Q k N K : Nat} (s : BlockStock F ρ T R)
    (nums : TinyNumerics C T R d z n Q k N K)
    (test : (A : Plan C 21 T R) → ((i : Fin b)→Fin (F i).order→Fin 21)→Fin 21→WeightBook b) :
    ∃ W : Accepted C T R d z, ∀ j x,
      sigma*totalWeight (test W.plan W.ip j) 1-slack (cellSize b j) d ≤
        columnWeight (test W.plan W.ip j) W.mask 1 x := by
  have rBig : (1000:Rat)≤(R:Rat)^4 := by
    have p := Rat.natCast_le_natCast.mpr
      (Nat.pow_le_pow_left (show 10≤R by have a := s.big; omega) 4)
    push_cast at p
    exact Rat.le_trans (by decide +kernel) p
  have up := fun i => (s.near i).2
  have t0 := s.t0
  have t4 : (T:Rat)≤exactMean F/4 := by have h := s.Tsmall; grind
  let root (i : Fin b) := Classical.choose (core_root _ (s.sizes i))
  obtain ⟨A,mass⟩ := plan_with_floor C 21 T R root (fun _ _ => 0) s.T0 t4 s.t0
    (Rat.le_trans (by decide +kernel) rBig) (Rat.le_of_lt s.ρ0)
    (Rat.le_trans s.ρfew (by decide +kernel)) s.sizes s.near s.core s.tip
  obtain ⟨P,same,bal,budget⟩ := A.balanced_scaled_cells_both s.t0 s.ρ0 s.ρfew s.large s.tip
    (fun i => (mass i).2)
  rw [←same] at mass
  have raw (i : Fin b) (j : Fin 21) : PoolBound (ρ:=ρ) P.pool i j (P.goodList i) := by
    unfold PoolBound w
    rw [show (42:Rat)*ρ*exactMean F=21*(2*ρ*exactMean F) by grind]
    exact bal i j
  obtain ⟨ip,joint⟩ := P.joint_pools s.t0 s.large s.T0 s.Tsmall rBig s.ρ0
    (Rat.le_trans s.ρfew (by decide +kernel)) s.sizes up s.core s.tip
  let W := P.pairBook ip s.t0 s.sizes up
  let both := extraBook W (test P ip)
  obtain ⟨pos,small,low,high⟩ := mask_costs s.big nums.eps
  obtain ⟨ω,_,pass,st,X,sample,bad,expansion⟩ :=
    P.guarded_diffuse_sample_checked ip s.t0 s.ρ0 s.ρfew s.large s.T0 s.big s.sizes up s.core s.tip
      mass n Q d k nums.Q0 nums.d0 nums.order nums.cells nums.rank both (maskCost R) pos small
      nums.room nums.eps nums.micro budget
  have L : 462≤b := by have a := s.large; omega
  have check := primary_checks P ip s.t0 s.sizes up (test P ip) L (project ω) d nums.d0 pass
  have tinyρ : ρ≤(1:Rat)/2000 := Rat.le_trans s.ρfew (by decide +kernel)
  let H := P.selectedTilt ip sample rfl L s.t0 s.T0 tinyρ s.core s.tip joint
  let dummy : Fin b := ⟨0,by omega⟩
  let D := P.compile_native_walk ip L (project ω) W sample true dummy (fun j => (joint.1 j).1)
    s.t0 s.T0 s.big tinyρ s.sizes up s.core s.tip bad nums.micro (fun j => slack (cellSize b j) d)
    check (fun j => high _)
  have cap0 : 0≤(C.threshold:Rat)/exactMean F :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr s.t0))
  obtain ⟨word,reach,safe,post,bands,h,paid,pay⟩ :=
    P.compiled_native_internal_payment_bands ip L (project ω) sample dummy H s.t0 s.T0 s.big
      tinyρ s.sizes up s.two s.core s.tip bad nums.micro d (by have a := nums.d0; omega)
      check (fun j => low _) nums.room nums.eps joint.1 s.within s.ρ0 expansion D _ cap0 Rat.le_refl
      N K z nums.z0 nums.zsmall nums.size nums.tiny nums.many
  exact ⟨⟨s,P,ip,raw,joint,project ω,check,X,st,sample,bad,H,rfl,dummy,D,word,reach,safe,
    post,bands,h,paid,pay⟩,fun j x => ((pass j).reads 1 x).1⟩
theorem accepted_of_tiny {n Q k N K : Nat} (s : BlockStock F ρ T R)
    (nums : TinyNumerics C T R d z n Q k N K) : Nonempty (Accepted C T R d z) := by
  obtain ⟨W,_⟩ := accepted_of_tiny_with s nums
    (fun A ip => A.pairBook ip s.t0 s.sizes (fun i => (s.near i).2))
  exact ⟨W⟩

namespace Accepted
variable (W : Accepted C T R d z)

noncomputable def other (x : Fin b) : Rat :=
  (W.plan.goodBook (W.D.walk.realized W.word) (W.plan.postTasks W.ip) W.plan.otherFlag x:Rat)

noncomputable def remaining := residualGraph W.h.frames (W.paid.map Prod.fst)

/-- Payment theorem for an *accepted physical word*. The outstanding
non-numerical estimate concerns only the other-type oscillation within
one cell, not an approximation for every sample and ordinary bill. -/
theorem reserve {n : Nat} {k : Int} {δ v : Rat}
    (many : 1≤(b:Rat)*ρ)
    (w0 : 0<ρ*(n:Rat)) (classify : ∀ i,sizeClass F ρ n i=k)
    (δ0 : 0≤δ) (v0 : 0≤v) (z0 : 0≤z) (budget : 125*δ≤sampleAlpha)
    (width : ρ*(n:Rat)+(T:Rat)+(b:Rat)≤δ*exactMean F)
    (capacity : totalError T R ρ (exactMean F) (priceSpread R (exactMean F) z v)+
        adverse ρ (exactMean F) R+(b:Rat)≤δ*exactMean F)
    (otherSpread : CellSpread W.other v) :
    W.remaining.DegreeBand (exactMean F) (δ*exactMean F) ∧
    Nonempty (W.remaining.Reserve (reserveSize (exactMean F))) := by
  let s := W.stock
  have size : 462≤b := by have h := s.large; omega
  have t0 := Rat.le_of_lt s.t0
  have u0 : 0≤priceSpread R (exactMean F) z v :=
    Rat.add_nonneg v0 (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel)
      (Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel)
        (Rat.le_of_lt (outlierScale_pos R s.big))) z0)) t0)
  have c := Eq.mp (congrArg (fun V => W.plan.OrdinaryBands W.ip V z (W.D.walk.realized W.word)) W.measured) W.bounds
  have spread := W.plan.compensated_spread W.ip W.sample rfl size s.t0 s.T0
    (Rat.le_trans s.ρfew (by decide +kernel)) s.core s.tip W.joint c otherSpread
  exact W.plan.reserve_of_cell_spread W.ip W.pay W.sample W.post rfl rfl W.joint W.balanced
    size t0 (Rat.le_of_lt s.ρ0) many (fun i => (s.near i).2) s.core s.tip W.initialBad
    n w0 k classify δ _ δ0 u0 budget width capacity spread

end Accepted

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
