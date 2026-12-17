module
public import BHPT.TerminalPinFibreLower

@[expose] public section

namespace BHPT.AtomPrep.PinSample
open Coins Nibble Binary TerminalMoments FamilyAnchorState.NativeAnchorRun

private theorem pow_add' {q : Rat} (q0 : 0<q) (a b : Nat) :
    q^(a+b)=q^a*q^b := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt q0),Rat.zpow_natCast,Rat.zpow_natCast]

private theorem pow_mul' {q : Rat} (q0 : 0<q) (a b : Nat) :
    q^(a*b)=(q^a)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,pow_add' q0,ih,Rat.pow_succ]

private theorem exp_le {s : Rat} (s0 : 0≤s) {a b : Nat} (h : a≤b) :
    (1+s)^a≤(1+s)^b := by
  have z : 0<1+s := by grind
  have ba := Nat.sub_add_cancel h
  have e : a+(b-a)=b := by omega
  rw [←e,pow_add' z]
  have u := unit_bernoulli s s0 (b-a)
  have w := Rat.mul_nonneg (Rat.natCast_nonneg (a:=b-a)) s0
  have h₁ : 1≤(1+s)^(b-a) := by grind
  have h₂ := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.pow_nonneg (Rat.le_of_lt z) : 0≤(1+s)^a)
  rwa [Rat.mul_one] at h₂

private theorem pow_base_le {a b : Rat} (a0 : 0≤a) (le : a≤b) (n : Nat) : a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a0)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans a0 le)))

/-- Rational counterpart of `(1-s*j) exp(s*j) ≤ 1`, with exact powers
and no analytic library. -/
private theorem unit_product (s : Rat) (s0 : 0≤s) (j : Nat) :
    (1-(j:Rat)*s)*(1+s)^j≤1 := by
  induction j with
  | zero => simp <;> grind
  | succ j ih =>
    have e : (1-((j:Rat)+1)*s)*(1+s)≤1-(j:Rat)*s := by
      have h := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤(j:Rat)+1 by
        have j0 := Rat.natCast_nonneg (a:=j); grind) s0) s0
      grind
    have p := Rat.mul_le_mul_of_nonneg_right e (Rat.pow_nonneg (show 0≤1+s by grind) : 0≤(1+s)^j)
    rw [Rat.natCast_add,Rat.pow_succ]
    exact Rat.le_trans (by grind) ih

private def lowerSteps (s x : Rat) : Nat := natCeil (x*s⁻¹)-1

private theorem lower_steps_bounds {s x : Rat} (s0 : 0<s) (x0 : 0≤x) :
    (lowerSteps s x:Rat)*s≤x ∧ x≤((lowerSteps s x:Rat)+1)*s := by
  let y := x*s⁻¹
  let j := natCeil y
  have y0 : 0≤y := Rat.mul_nonneg x0 (Rat.le_of_lt (Rat.inv_pos.mpr s0))
  have inv := Rat.inv_mul_cancel s (Rat.ne_of_gt s0)
  have ys : y*s=x := by dsimp [y]; grind
  have c := natCeil_between y y0
  have hi : y≤((j-1:Nat):Rat)+1 := by
    have jle : j≤j-1+1 := by omega
    have q := Rat.natCast_le_natCast.mpr jle
    rw [Rat.natCast_add] at q
    exact Rat.le_trans c.1 q
  have lo : ((j-1:Nat):Rat)≤y := by
    by_cases h : j=0
    · simpa [h] using y0
    · have e : j-1+1=j := by omega
      have f := congrArg (fun a : Nat => (a:Rat)) e
      rw [Rat.natCast_add] at f
      have e₂ : (j:Rat)<y+1 := c.2
      grind
  have L := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt s0)
  have U := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt s0)
  rw [ys] at L U
  exact ⟨L,U⟩

private theorem product_times_steps (s : Rat) (s0 : 0<s) (X : List Rat)
    (bounds : ∀ x∈X,0≤x ∧ x≤1) :
    ((X.map (fun x=>1-x)).prod)*(1+s)^((X.map (lowerSteps s)).sum)≤1 := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have hx := bounds x List.mem_cons_self
    have h := lower_steps_bounds s0 hx.1
    have A := unit_product s (Rat.le_of_lt s0) (lowerSteps s x)
    have s1 : 0<1+s := by grind
    have b := Rat.mul_le_mul_of_nonneg_right (show 1-x≤1-(lowerSteps s x:Rat)*s by grind)
      (Rat.pow_nonneg (Rat.le_of_lt s1) : 0≤(1+s)^(lowerSteps s x))
    have a := Rat.le_trans b A
    have d := ih (fun y m => bounds y (List.mem_cons_of_mem _ m))
    have z : 0≤(1-x)*(1+s)^(lowerSteps s x) :=
      Rat.mul_nonneg (by grind) (Rat.pow_nonneg (Rat.le_of_lt s1))
    have p := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left d z) (by simpa only [Rat.mul_one] using a)
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add' s1]
    exact le_of_eq_of_le (by grind) p

private theorem steps_sum (s : Rat) (s0 : 0<s) (X : List Rat)
    (good : ∀ x∈X,0≤x) :
    X.sum≤((((X.map (lowerSteps s)).sum:Nat):Rat)+(X.length:Rat))*s := by
  induction X with
  | nil => simp <;> grind
  | cons x X ih =>
    have a := (lower_steps_bounds s0 (good x List.mem_cons_self)).2
    have b := ih (fun y m => good y (List.mem_cons_of_mem _ m))
    simp only [List.sum_cons,List.map_cons,List.length_cons,Rat.natCast_add]
    grind


/-- Explicit tilted rational base; no limit or real exponential. -/
def lowerBase (k m : Nat) : Rat :=
  ((1+((k*m:Nat):Rat)⁻¹)^k)⁻¹

theorem lower_base_pos (k m : Nat) (k0 : 0<k) (m0 : 0<m) : 0<lowerBase k m := by
  have z := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos k0 m0))
  exact Rat.inv_pos.mpr (Rat.pow_pos (by grind))

theorem lower_base_le_one (k m : Nat) (k0 : 0<k) (m0 : 0<m) : lowerBase k m≤1 := by
  let s := ((k*m:Nat):Rat)⁻¹
  let Q := 1+s
  have s0 : 0≤s := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos k0 m0)))
  have p := exp_le s0 (a:=0) (b:=k) (Nat.zero_le _)
  rw [Rat.pow_zero] at p
  have z : 0<Q^k := Rat.pow_pos (by dsimp [Q]; grind)
  have W := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt (Rat.inv_pos.mpr z))
  rw [Rat.one_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt z)] at W
  exact W

private theorem prod_nonneg' (L : List Rat) (h : ∀ x∈L,0≤x) : 0≤L.prod := by
  induction L with
  | nil => decide
  | cons x L ih =>
    exact Rat.mul_nonneg (h x List.mem_cons_self) (ih (fun x m => h x (List.mem_cons_of_mem _ m)))

/-- Uniform dyadic budget using only total true drift and the number
of fibres. The additive charges are one grid tick per hub and
one block per bit; no upper bound on the number of tested hosts. -/
theorem lower_product_budget (μ : List Rat) (k m cap bits : Nat)
    (k0 : 0<k) (m0 : 0<m) (good : ∀ p∈μ,0≤p ∧ p≤1)
    (paid : (cap:Rat)+(μ.length:Rat)*(k:Rat)⁻¹+((m*bits:Nat):Rat)≤
      (m:Rat)*((m:Rat)+1)⁻¹*μ.sum) :
    (μ.map (fun p=>1+(lowerBase k m-1)*p)).prod≤
      (lowerBase k m)^cap*((2:Rat)^bits)⁻¹ := by
  let s := ((k*m:Nat):Rat)⁻¹
  let Q := 1+s
  let q := lowerBase k m
  let X := μ.map (fun p=>(1-q)*p)
  let P := (X.map (fun x=>1-x)).prod
  let J := (X.map (lowerSteps s)).sum
  have km : 0<((k*m:Nat):Rat) := Rat.natCast_pos.mpr (Nat.mul_pos k0 m0)
  have s0 := Rat.inv_pos.mpr km
  have q0 := lower_base_pos k m k0 m0
  have q1 := lower_base_le_one k m k0 m0
  have Q0 : 0<Q := by dsimp [Q]; grind
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt km)
  change (((k*m:Nat):Rat)*s)=1 at inv
  have invk := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr k0))
  have bits0 := Rat.natCast_nonneg (a:=bits)
  have xbounds : ∀ x∈X,0≤x ∧ x≤1 := by
    intro x h
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp h
    have h := good p hm
    have p0 := Rat.mul_nonneg (show 0≤1-q by grind) h.1
    have p1 := Rat.mul_le_mul_of_nonneg_right (show 1-q≤1 by grind) h.1
    rw [Rat.one_mul] at p1
    exact ⟨p0,Rat.le_trans p1 h.2⟩
  have qinv : Q^k*q=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.pow_pos Q0))
  have bern := unit_bernoulli s (Rat.le_of_lt s0) k
  have bern' := Rat.mul_le_mul_of_nonneg_right bern (Rat.le_of_lt q0)
  rw [qinv] at bern'
  have ks : (k:Rat)*s*(m:Rat)=1 := by rw [Rat.natCast_mul] at inv; grind
  have mplus0 : 0<(m:Rat)+1 := by have a := Rat.natCast_nonneg (a:=m); grind
  have minv := Rat.mul_inv_cancel _ (Rat.ne_of_gt mplus0)
  have credit : s*(m:Rat)*((m:Rat)+1)⁻¹*(k:Rat)≤1-q := by
    have a := Rat.mul_le_mul_of_nonneg_right bern' (Rat.natCast_nonneg (a:=m))
    have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt (Rat.inv_pos.mpr mplus0))
    change (1+(k:Rat)*s)*q≤1 at bern'
    have e : ((m:Rat)+1)*q≤(m:Rat) := by
      have h := Rat.mul_le_mul_of_nonneg_right bern' (Rat.natCast_nonneg (a:=m))
      calc
        _ = ((1+(k:Rat)*s)*q)*(m:Rat) := by grind
        _ ≤ _ := by simpa only [Rat.one_mul] using h
    have f := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Rat.inv_pos.mpr mplus0))
    have fq : q≤(m:Rat)*((m:Rat)+1)⁻¹ := by
      calc
        _ = (((m:Rat)+1)*q)*((m:Rat)+1)⁻¹ := by grind
        _ ≤ _ := f
    calc
      _ = ((m:Rat)+1)⁻¹ := by grind
      _ ≤ _ := by grind
  have charge : ((k*cap+k*m*bits:Nat):Rat)*s+(X.length:Rat)*s≤X.sum := by
    have sum0 : 0≤μ.sum := by simpa only [List.map_id] using sum_nonneg μ id (fun p hp=> (good p hp).1)
    have c := Rat.mul_le_mul_of_nonneg_right credit sum0
    have b := Rat.mul_le_mul_of_nonneg_right paid (show 0≤(k:Rat)*s from
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt s0))
    have C : X.sum=(1-q)*μ.sum := by dsimp [X]; rw [rat_sum_map_scale,List.map_id']
    simp only [C,Rat.natCast_add,Rat.natCast_mul]
    rw [Rat.natCast_mul] at b
    exact Rat.le_trans (by grind) c
  have enough := steps_sum s s0 X (fun x h=>(xbounds x h).1)
  have leJ : k*cap+k*m*bits≤J := by
    apply Rat.natCast_le_natCast.mp
    apply Rat.le_of_mul_le_mul_right _ s0
    change (↑(k*cap+k*m*bits):Rat)*s≤(J:Rat)*s
    grind
  have big := exp_le (Rat.le_of_lt s0) leJ
  have nonneg : 0≤P := by
    unfold P
    exact prod_nonneg' _ (fun x h => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      have hx := (xbounds x hx).2
      grind)
  have U := Rat.mul_le_mul_of_nonneg_left big nonneg
  have unit := product_times_steps s s0 X xbounds
  have lhs := Rat.le_trans U unit
  have base₂ := unit_bernoulli s (Rat.le_of_lt s0) (k*m)
  rw [inv] at base₂
  have tt : (2:Rat)≤Q^(k*m) := by grind
  have tt' := pow_base_le (by decide : (0:Rat)≤2) tt bits
  rw [pow_add' Q0,pow_mul' Q0 k cap,pow_mul' Q0 (k*m) bits] at lhs
  have joined : P*(Q^k)^cap*(2:Rat)^bits≤1 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left tt' (Rat.mul_nonneg nonneg
      (Rat.pow_nonneg (Rat.le_of_lt (Rat.pow_pos Q0))))) (by grind)
  have A (n : Nat) : (Q^k)^n*q^n=1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      calc
        _ = ((Q^k)^n*q^n)*(Q^k*q) := by grind
        _ = 1 := by rw [ih,qinv,Rat.one_mul]
  have Z := Rat.mul_inv_cancel ((2:Rat)^bits) (Rat.ne_of_gt (Rat.pow_pos (by decide)))
  have step := Rat.mul_le_mul_of_nonneg_right joined (show 0≤q^cap*((2:Rat)^bits)⁻¹ from Rat.mul_nonneg
    (Rat.pow_nonneg (Rat.le_of_lt q0)) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))))
  have p_eq : (μ.map (fun p=>1+(q-1)*p)).prod=P := by
    unfold P X
    rw [List.map_map]
    apply congrArg List.prod
    exact List.map_congr_left (fun x _ => by change 1+(q-1)*x=1-(1-q)*x; grind)
  change (μ.map (fun p=>1+(q-1)*p)).prod≤q^cap*((2:Rat)^bits)⁻¹
  rw [p_eq]
  have eq : P*(Q^k)^cap*(2:Rat)^bits*(q^cap*((2:Rat)^bits)⁻¹)=P := by
    have a := A cap
    grind
  rwa [eq,Rat.one_mul] at step


/-- Explicit grid and tilt scale for a linear-size roster. -/
def retentionScale (D : Nat) (ε : Rat) : Nat :=
  natCeil (4*(D:Rat)*ε⁻¹)+1

theorem retention_scale_pos (D : Nat) (ε : Rat) : 0<retentionScale D ε := by
  unfold retentionScale
  omega

theorem retention_scale_cost (D : Nat) (ε : Rat) (e0 : 0<ε) :
    (D:Rat)*(retentionScale D ε:Rat)⁻¹≤ε/4 := by
  let K := retentionScale D ε
  have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt e0)
  have h := (natCeil_between (4*(D:Rat)*ε⁻¹)
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr e0)))).1
  have b := Rat.natCast_le_natCast.mpr (Nat.le_succ (natCeil (4*(D:Rat)*ε⁻¹)))
  change (natCeil (4*(D:Rat)*ε⁻¹):Rat)≤(K:Rat) at b
  have t := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h b) (Rat.le_of_lt e0)
  have K0 : 0<(K:Rat) := Rat.natCast_pos.mpr (retention_scale_pos D ε)
  have q := Rat.mul_inv_cancel _ (Rat.ne_of_gt K0)
  have j := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt (Rat.inv_pos.mpr K0))
  change (D:Rat)*(K:Rat)⁻¹≤ε/4
  have four := Rat.mul_inv_cancel 4 (by decide)
  rw [Rat.div_def]
  have j0 : 4*(D:Rat)*(K:Rat)⁻¹≤ε := by
    have es : ε⁻¹*ε=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt e0)
    have lt : (4*(D:Rat)*ε⁻¹)*ε=4*(D:Rat) := by rw [Rat.mul_assoc,es,Rat.mul_one]
    have rt : ((K:Rat)*ε)*(K:Rat)⁻¹=ε := by grind
    rwa [lt,rt] at j
  have t0 := Rat.mul_le_mul_of_nonneg_right j0 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
  calc
    _ = (4*(D:Rat)*(K:Rat)⁻¹)*4⁻¹ := by grind
    _ ≤ _ := t0

private theorem mean_unit {α : Type} [DecidableEq α] (f : FibreScore α)
    (h : ∀ L,f.1.Legal L→f.2 L≤1) : f.mean≤1 := by
  have r := uniform_mono f.1.distinct f.1.enough (f:=fun L=>(f.2 L:Rat))
    (g:=fun _=>1) (fun L a b c=>Rat.natCast_le_natCast.mpr (h L ⟨a,b,c⟩))
  rwa [uniform_const] at r

theorem retention_budget_at_margin {α : Type} [DecidableEq α] (S : List (FibreScore α))
    (D v cap bits : Nat) (ε : Rat) (e0 : 0<ε)
    (roster : S.length≤D*v) (unit : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤1)
    (gap : (cap:Rat)+ε*(v:Rat)≤(S.map FibreScore.mean).sum)
    (large : ((retentionScale D ε*bits:Nat):Rat)≤ε*(v:Rat)/2) :
    let K := retentionScale D ε
    (S.map (fun f=>1+(lowerBase K K-1)*f.mean)).prod≤
      (lowerBase K K)^cap*((2:Rat)^bits)⁻¹ := by
  intro K
  let μ := S.map FibreScore.mean
  have good : ∀ p∈μ,0≤p ∧ p≤1 := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    exact ⟨f.mean_nonneg,mean_unit f (unit f hf)⟩
  have size : (μ.length:Rat)≤(D:Rat)*(v:Rat) := by
    simp only [μ,List.length_map,←Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr roster
  have mean := rat_sum_map_le μ id (fun _ => 1) (fun p hp => (good p hp).2)
  rw [List.map_id,rat_sum_const,Rat.mul_one] at mean
  have K0 : 0<(K:Rat) := Rat.natCast_pos.mpr (retention_scale_pos D ε)
  have Kp0 : 0<(K:Rat)+1 := by grind
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr K0)
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr Kp0)
  have r := retention_scale_cost D ε e0
  have ratio : ((K:Rat)+1)⁻¹≤(K:Rat)⁻¹ := by
    have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt K0)
    have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt Kp0)
    have z := Rat.mul_le_mul_of_nonneg_right (show (K:Rat)≤(K:Rat)+1 by grind)
      (Rat.mul_nonneg inv0 p0)
    grind
  have v0 := Rat.natCast_nonneg (a:=v)
  have u := Rat.mul_le_mul_of_nonneg_right size inv0
  have ur := Rat.mul_le_mul_of_nonneg_right r v0
  have hlen : (μ.length:Rat)*(K:Rat)⁻¹≤ε/4*(v:Rat) := Rat.le_trans u (by grind)
  have loss : μ.sum*((K:Rat)+1)⁻¹≤ε/4*(v:Rat) := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right mean p0)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ratio Rat.natCast_nonneg) hlen)
  have eq : (K:Rat)*((K:Rat)+1)⁻¹*μ.sum=μ.sum-μ.sum*((K:Rat)+1)⁻¹ := by
    have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt Kp0)
    grind
  have paid : (cap:Rat)+(μ.length:Rat)*(K:Rat)⁻¹+((K*bits:Nat):Rat)≤
      (K:Rat)*((K:Rat)+1)⁻¹*μ.sum := by
    rw [eq]
    change (cap:Rat)+ε*(v:Rat)≤μ.sum at gap
    change ((K*bits:Nat):Rat)≤ε*(v:Rat)/2 at large
    rw [Rat.div_def] at large hlen loss
    grind
  simpa only [μ,List.map_map,Function.comp_def] using
    lower_product_budget μ K K cap bits (retention_scale_pos D ε) (retention_scale_pos D ε) good paid

end BHPT.AtomPrep.PinSample
