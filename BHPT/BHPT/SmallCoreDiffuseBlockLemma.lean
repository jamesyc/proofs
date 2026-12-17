module
public import BHPT.SmallCoreDiffuseJointPayment

@[expose] public section

/-! Diffuse block lemma. The threshold, mode, physical word, internal
payment and regular reserve are constructed from the original trees. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
open Internal
variable {n Q : Nat} {δ : Rat}

theorem paid_nontiny (p : BlockParameters b n Q T R δ)
    (scale : 600000*precision R≤δ)
    (C : Prepared F (exactMean F) (precision R))
    (s : BlockStock F (precision R) T R)
    (mean : (n:Rat)/2≤exactMean F) (w0 : 0<precision R*(n:Rat))
    (sameClass : ∃ key,∀ i,sizeClass F (precision R) n i=key)
    (pass : ((1:Rat)/20*exactMean F)*(b:Rat)≤aboveTotal F C.threshold)
    (outside : (1:Rat)/(n.log2:Rat)^3≤(C.threshold:Rat)/exactMean F) :
    Nonempty (PaidBlock F T R δ) := by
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
  have raw (i : Fin b) (j : Fin 21) : PoolBound (ρ:=precision R) P.pool i j (P.goodList i) := by
    unfold PoolBound w
    rw [show (42:Rat)*precision R*exactMean F=21*(2*precision R*exactMean F) by grind]
    exact bal i j
  obtain ⟨ip,joint⟩ := P.joint_pools s.t0 s.large s.T0 s.Tsmall rBig s.ρ0
    (Rat.le_trans s.ρfew (by decide +kernel)) s.sizes up s.core s.tip
  let both := extraBook (P.suffixBook ip true s) (P.suffixBook ip false s)
  have num := p.fine
  obtain ⟨pos,small,_,high⟩ := mask_costs s.big num.eps
  let τ := (C.threshold:Rat)/exactMean F
  have τ0 : 0<τ := Rat.mul_pos (Rat.natCast_pos.mpr C.positive) (Rat.inv_pos.mpr s.t0)
  have n4 := p.bounds.2.2.2.2
  have rank := Moments.rank_grows n (by omega) τ τ0 outside
  have Q0 : 0<Q := by have a:=p.groups;have c:=p.big;omega
  have shape : b=2*(n/(2*Q)) := p.shape
  have order : originalGrowingOrder (22*maskDen R) Q≤n := Nat.le_trans (Nat.le_max_left _ _) p.large
  obtain ⟨ω,_,checked,inter,st,X,sample,bad,expansion⟩ :=
    P.guarded_diffuse_sample_rank ip s.t0 s.ρ0 s.ρfew s.large s.T0 s.big s.sizes up s.core s.tip
      mass n Q (maskDen R) (Moments.rank τ) Q0 num.dp order (by omega) rank both
      (maskCost R) pos small num.room num.eps num.micro budget
  have L : 462≤b := by have a := s.large; omega
  have tinyρ : precision R≤(1:Rat)/2000 := Rat.le_trans s.ρfew (by decide +kernel)
  let H := P.selectedTilt ip sample rfl L s.t0 s.T0 tinyρ s.core s.tip joint
  let dummy : Fin b := ⟨0,by omega⟩
  let D := P.compile_native_walk ip L (project ω) both sample false dummy (fun j => (joint.1 j).1)
    s.t0 s.T0 s.big tinyρ s.sizes up s.core s.tip bad num.micro
      (fun j => slack (cellSize b j) (maskDen R)) checked (fun j => high _)
  obtain ⟨word,reach,_⟩ := D.run.exists_below (fun _ => 0) 1
    (by rw [Weighted.Run.mean_const];decide +kernel)
  let W : Bench C T R (maskDen R) := ⟨s,P,ip,joint,project ω,both,checked,X,st,sample,bad,
    false,false,rfl,H,dummy,D,word,reach,rfl⟩
  have test : ∀ tag,(W.retag rfl tag).Test := by
    intro tag j x
    cases tag
    · exact ((checked j).reads 1 x).1
    · exact ((checked j).reads 0 x).1
  exact W.settle rfl p test scale mean w0 sameClass pass raw inter expansion

theorem paid_diffuse (p : BlockParameters b n Q T R δ)
    (scale : 600000*precision R≤δ) (G : Homogeneous F n T R) :
    Nonempty (PaidBlock F T R δ) := by
  obtain ⟨mean,width,s,C,pass⟩ := raw_stock p G
  by_cases tiny : (C.threshold:Rat)/exactMean F≤1/(n.log2:Rat)^3
  · obtain ⟨key,classify⟩ := G.same
    obtain ⟨W,deg,⟨factor⟩⟩ := tiny_block_reserve s (p.numerics C tiny)
      p.many width classify mean p.short Rat.le_refl Rat.le_refl p.scale p.budget
    exact ⟨⟨C,pass,W.plan,W.D.walk.realized W.word,W.h,W.paid,W.pay,deg,factor⟩⟩
  exact paid_nontiny p scale C s mean width G.same pass (Rat.le_of_lt (Rat.not_le.mp tiny))

/-- VL diffuse block at the prescribed order, with no threshold restriction.
Only original vertex labels, core counts, size class and pile sizes enter. -/
theorem paid_diffuse_even (big : 1000000≤R) (groups : R≤Q)
    (scale : 600000*precision R≤δ) (budget : 125*δ≤sampleAlpha)
    (large : tinyDiffuseCutoff Q R≤n)
    (F : Family (evenBlock Q n))
    (lower : ∀ i,(n:Rat)/2≤((F i).size:Rat)) (upper : ∀ i,(F i).size≤2*n)
    (same : ∃ key,∀ i,sizeClass F (precision R) n i=key)
    (cores : ∀ i,(F i).coreCount≤n/coreDen Q R)
    (diffuse : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤precision R*(n:Rat)) :
    Nonempty (PaidBlock F (n/coreDen Q R) R δ) := by
  have prior : 300000*precision R≤δ := by have h:=precision_pos big; grind
  exact paid_diffuse (block_parameters big groups prior budget large) scale
    ⟨lower,upper,same,cores,diffuse⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
