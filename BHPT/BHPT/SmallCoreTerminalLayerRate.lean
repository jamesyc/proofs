module
public import BHPT.SmallCoreTerminalBaseline

@[expose] public section

/-! Quantitative conversion from the installed degree band to the
near-full equitable first-layer floor; no choices of colors or layer
sizes are left as algorithmic assumptions. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies.Prescribed BlockEligibility

private theorem floor_bounds (r : Rat) (r0 : 0≤r) :
    let f := r.floor.toNat
    (f:Rat)≤r ∧ r<(f:Rat)+1 ∧ ∀ n : Nat,(n:Rat)≤r→n≤f := by
  dsimp only
  have no : 0≤r.floor := Rat.le_floor_iff.mpr (by simpa using r0)
  have cast : (r.floor.toNat:Int)=r.floor := Int.toNat_of_nonneg no
  have eq : (r.floor.toNat:Rat)=(r.floor:Rat) := by
    rw [←Rat.intCast_natCast,cast]
  constructor
  · rw [eq]
    exact Rat.floor_le _
  · constructor
    · rw [eq]
      simpa only [Rat.intCast_add,Rat.intCast_one] using Rat.lt_floor_add_one r
    · intro n hn
      apply Int.ofNat_le.mp
      rw [cast]
      apply Rat.le_floor_iff.mpr
      simpa only [Rat.intCast_natCast] using hn

theorem near_full_layers (b stock debit : Nat) (t err rho : Rat)
    (b0 : 0<b) (rho0 : 0<rho) (rho1 : rho≤1)
    (wide : 4≤rho*(b:Rat)) (live : 0<t-(debit:Rat))
    (err0 : 0≤err) (quiet : err≤rho*(t-(debit:Rat))/16)
    (mass : (b:Rat)*(t-err)≤(stock:Rat)+(b:Rat)*(debit:Rat)) :
    ∃ colors floor : Nat,
      (∀ k : Nat,(k:Rat)≤t+err→k≤debit+colors) ∧
      colors*floor+colors≤stock ∧
      (1-rho)*(b:Rat)≤(floor:Rat) := by
  let g := t-(debit:Rat)
  let a := (1-rho)*(b:Rat)
  let c := g+err
  have bPos : 0<(b:Rat) := Rat.natCast_pos.mpr b0
  have c0 : 0≤c := by unfold c g; grind
  have a0 : 0≤a := Rat.mul_nonneg (by grind) (Rat.le_of_lt bPos)
  let colors := c.floor.toNat
  let floor := a.floor.toNat+1
  have cRate := (floor_bounds c c0).1
  have fRate := (floor_bounds a a0).2.1
  have fMin := (floor_bounds a a0).1
  have upFloor : (floor:Rat)+1≤(1-rho/2)*(b:Rat) := by
    unfold floor
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    change 4≤rho*(b:Rat) at wide
    change (a.floor.toNat:Rat)≤(1-rho)*(b:Rat) at fMin
    grind
  have factorNonneg : 0≤(1-rho/2)*(b:Rat) := Rat.mul_nonneg (by grind) (Rat.le_of_lt bPos)
  have cFloor := Rat.mul_le_mul_of_nonneg_right cRate factorNonneg
  have adjust := Rat.mul_le_mul_of_nonneg_left upFloor (Rat.natCast_nonneg (a:=colors))
  have shift : 2*err≤(rho/2)*g := by
    have nonneg := Rat.mul_nonneg (Rat.le_of_lt rho0) (Rat.le_of_lt live)
    change err≤rho*g/16 at quiet
    grind
  have cost : c*(1-rho/2)≤g-err := by
    have save := Rat.mul_nonneg (Rat.le_of_lt rho0) err0
    unfold c
    grind
  have scaled := Rat.mul_le_mul_of_nonneg_right cost (Rat.le_of_lt bPos)
  have stockCast : (colors:Rat)*((floor:Rat)+1)≤(stock:Rat) := by
    change (colors:Rat)≤t-(debit:Rat)+err at cRate
    change (colors:Rat)*((1-rho/2)*(b:Rat))≤(t-(debit:Rat)+err)*((1-rho/2)*(b:Rat)) at cFloor
    have top : (g-err)*(b:Rat)≤(stock:Rat) := by
      unfold g
      grind
    have middle : (colors:Rat)*((1-rho/2)*(b:Rat))≤(g-err)*(b:Rat) := by
      change (colors:Rat)*((1-rho/2)*(b:Rat))≤c*((1-rho/2)*(b:Rat)) at cFloor
      exact Rat.le_trans cFloor (by rwa [Rat.mul_assoc] at scaled)
    exact Rat.le_trans adjust (Rat.le_trans middle top)
  refine ⟨colors,floor,?_,?_,?_⟩
  · intro k cap
    by_cases kd : k≤debit
    · omega
    · have cast := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge kd)))
      push_cast at cast
      have kcap : ((k-debit:Nat):Rat)≤c := by unfold c g; grind
      have h := (floor_bounds c c0).2.2 _ kcap
      change k-debit≤colors at h
      omega
  · apply Rat.natCast_le_natCast.mp
    push_cast
    grind
  · unfold floor
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    exact Rat.le_of_lt fRate

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (used : List (Orientation.Arc (m+1+p)))
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {u : Nat} (K : CorrectedRows (withoutCycle Z.l) (Z.demandBeforeCycle used) (width n R) u
  (invoice (withoutCycle Z.l) C (width n R))
  (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))
variable (l3 : 3≤Z.l) (room : Z.PanelRoom)

theorem actual_layer_capacity (rho : Rat)
    (b0 : 0<width n R) (rho0 : 0<rho) (rho1 : rho≤1)
    (wide : 4≤rho*(width n R:Rat))
    (test : ∀ i,
      let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
      let e := δ*t+(Z.allowance:Rat)
      let g := t-(Z.secondTotal used C K i:Rat)
      0<g ∧ 0≤e ∧ e≤rho*g/16) :
    ∃ colors floor : Fin Z.l→Nat,
      (∀ i x,(Z.suffixDemand K.cycle l3 used room i).leftDegree x≤Z.secondTotal used C K i+colors i) ∧
      (∀ i x,(Z.suffixDemand K.cycle l3 used room i).rightDegree x≤Z.secondTotal used C K i+colors i) ∧
      (∀ i,colors i*floor i+colors i≤mass (firstList (withoutCycle Z.l) C i) (Z.firstQuotas used C K i)) ∧
      ∀ i,(1-rho)*(width n R:Rat)≤(floor i:Rat) := by
  classical
  have get (i : Fin Z.l) := by
    let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
    let e := δ*t+(Z.allowance:Rat)
    let v := Z.secondTotal used C K i
    let stock := mass (firstList (withoutCycle Z.l) C i) (Z.firstQuotas used C K i)
    have spent := congrArg (fun x : Nat => (x:Rat)) (Z.corrected_row_exact used C K l3 room i)
    push_cast at spent
    have band := (Z.actual_residual_band used l3 room K.cycle i).1
    have fee := test i
    change (stock:Rat)+(width n R:Rat)*(v:Rat)=_ at spent
    rw [←spent] at band
    exact near_full_layers (width n R) stock v t e rho b0 rho0 rho1 wide fee.1 fee.2.1 fee.2.2 band
  let colors i := Classical.choose (get i)
  let floor i := Classical.choose (Classical.choose_spec (get i))
  have Cspec i := Classical.choose_spec (Classical.choose_spec (get i))
  refine ⟨colors,floor,?_,?_,fun i => (Cspec i).2.1,fun i => (Cspec i).2.2⟩
  · intro i x
    have band := (Z.suffixPanel K.cycle l3 used room i).remaining_degree
    rw [show (Z.suffixPanel K.cycle l3 used room i).heads.length=Z.allowance from Z.cycle_heads_length i] at band
    exact (Cspec i).1 _ (band.1 x).2
  · intro i x
    have band := (Z.suffixPanel K.cycle l3 used room i).remaining_degree
    rw [show (Z.suffixPanel K.cycle l3 used room i).heads.length=Z.allowance from Z.cycle_heads_length i] at band
    exact (Cspec i).1 _ (band.2 x).2

end BHPT.SmallCore.Regular.Layout
