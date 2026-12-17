module
public import BHPT.SmallCoreTerminalMeanGeometry

@[expose] public section

/-! A deliberately loose fixed-scale construction of every numerical
input needed by Case C's terminal composition. Separate only the
original far/near load estimates and the finite size conditions. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BlockEligibility BipartiteCopies.Prescribed

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

structure TerminalCoarse (nu : Rat) (d : Nat) : Prop where
  positive : 0<nu
  tiny : nu≤(1:Rat)/1000000
  size : m+1+p=2*n+1
  large : (10:Rat)^9≤nu*(width n R:Rat)
  slim : (width n R:Rat)≤nu*(n:Rat)/(10:Rat)^8
  beta : β≤nu/(10:Rat)^8
  delta : 0≤δ ∧ δ≤nu/(10:Rat)^8
  close : let off := (width n R:Rat)*(Z.l:Rat)/2-
        rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat);
    -nu*(n:Rat)/(10:Rat)^7≤off ∧ off≤nu*(n:Rat)/(10:Rat)^7
  span : ∀ i j,Z.terminalMean i-Z.terminalMean j≤
      ((1:Rat)/2-nu/5)*((Z.l:Rat)*(width n R:Rat))
  light : (d:Rat)≤nu*(width n R:Rat)/(10:Rat)^10

private theorem rat_floor (x : Rat) (pos : 0≤x) :
    ((x.floor.toNat:Nat):Rat)≤x ∧ x<((x.floor.toNat:Nat):Rat)+1 := by
  have nonneg : 0≤x.floor := Rat.le_floor_iff.mpr (by simpa using pos)
  have coe : ((x.floor.toNat:Nat):Rat)=(x.floor:Rat) := by
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg nonneg]
  rw [coe]
  exact ⟨Rat.floor_le _,by simpa only [Rat.intCast_add,Rat.intCast_one] using Rat.lt_floor_add_one x⟩

def coarseFlowCap (nu : Rat) := ((nu*(width n R:Rat)/100).floor).toNat
def coarseRowRate (nu : Rat) (n : Nat) := ((nu*(n:Rat)/2000).floor).toNat

theorem coarse_numerics (nu : Rat) (d : Nat) (N : Z.TerminalCoarse nu d)
    (scale : Scale n R δ) (accepted : Accepted G n R (kept F m D)) :
    Z.TerminalNumerics (coarseFlowCap (n:=n) (R:=R) nu) (coarseRowRate nu n) d
      (nu/5) (nu/10) (nu/100) (nu*(n:Rat)/(10:Rat)^6) := by
  let u := coarseFlowCap (n:=n) (R:=R) nu
  let rate := coarseRowRate nu n
  let b := width n R
  have b0 := Rat.natCast_pos.mpr scale.wpos
  have n0 := Rat.natCast_pos.mpr scale.npos
  have nu0 := N.positive
  have capNu := N.tiny
  have nb := Rat.mul_pos nu0 b0
  have nn := Rat.mul_pos nu0 n0
  have ample := N.large
  have slim := N.slim
  have beta := N.beta
  have delta := N.delta
  have loss := N.light
  have fringe := Z.fringe_bound
  have mulBeta := Rat.mul_le_mul_of_nonneg_right beta (Rat.le_of_lt n0)
  have fridge : (Z.fringeLabels.length:Rat)≤3*nu*(n:Rat)/10^8 := by grind
  have allot := Z.terminal_primary_count N.size
  have allot' := congrArg (fun t : Nat => (t:Rat)) allot
  push_cast at allot'
  have bMass : (n:Rat)≤(Z.l:Rat)*(b:Rat) := by
    change (Z.l:Rat)*(b:Rat)+(Z.fringeLabels.length:Rat)=2*(n:Rat)+1 at allot'
    have nuN := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
    grind
  have total : Z.l*b≤2*n+1 := by change Z.l*b+Z.fringeLabels.length=2*n+1 at allot; omega
  have total' := Rat.natCast_le_natCast.mpr total
  push_cast at total'
  have tc : 100≤Z.l := by
    have bSmall : (100:Rat)*(b:Rat)<(n:Rat) := by
      have nuN := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
      change (b:Rat)≤nu*(n:Rat)/10^8 at slim
      grind
    apply Rat.natCast_le_natCast.mp
    have xx := Rat.le_of_mul_le_mul_right (Rat.le_trans (Rat.le_of_lt bSmall) bMass) b0
    exact xx
  have lcap : (Z.l:Rat)≤nu*(n:Rat)/10^8 := by
    have ll := Rat.mul_le_mul_of_nonneg_left ample (Rat.natCast_nonneg (a:=Z.l))
    have tt := Rat.mul_le_mul_of_nonneg_left total' (Rat.le_of_lt nu0)
    have np : (1:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr scale.npos
    have nv := Rat.mul_le_mul_of_nonneg_left np (Rat.le_of_lt nu0)
    change nu*((Z.l:Rat)*(b:Rat))≤nu*(2*(n:Rat)+1) at tt
    change (10:Rat)^9≤nu*(b:Rat) at ample
    grind
  have big : 10^9≤nu*(n:Rat) := by
    have bTiny : (b:Rat)≤(n:Rat) := by
      have nNu := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
      change (b:Rat)≤nu*(n:Rat)/10^8 at slim
      grind
    have ok := Rat.mul_le_mul_of_nonneg_left bTiny (Rat.le_of_lt nu0)
    exact Rat.le_trans ample ok
  have uInfo := rat_floor (nu*(b:Rat)/100) (by grind)
  have rInfo := rat_floor (nu*(n:Rat)/2000) (by grind)
  change (u:Rat)≤nu*(b:Rat)/100 ∧ nu*(b:Rat)/100<(u:Rat)+1 at uInfo
  change (rate:Rat)≤nu*(n:Rat)/2000 ∧ nu*(n:Rat)/2000<(rate:Rat)+1 at rInfo
  have uLow : nu*(b:Rat)/200≤(u:Rat) := by grind
  have rLow : nu*(n:Rat)/4000≤(rate:Rat) := by grind
  have halfCut : (Z.l:Rat)/4≤((Z.l/2-2:Nat):Rat) := by
    have g : Z.l≤4*(Z.l/2-2) := by omega
    have a := Rat.natCast_le_natCast.mpr g
    push_cast at a
    grind
  have flowCut : rate≤u*(Z.l/2-2) := by
    apply Rat.natCast_le_natCast.mp
    push_cast
    have y := Rat.mul_le_mul_of_nonneg_left halfCut (Rat.natCast_nonneg (a:=u))
    have a := Rat.mul_le_mul_of_nonneg_right uLow
      (show 0≤(Z.l:Rat)/4 by grind [Rat.natCast_nonneg (a:=Z.l)])
    have v := Rat.mul_le_mul_of_nonneg_left bMass (Rat.le_of_lt nu0)
    grind
  have rowMin (i : Fin Z.l) : (n:Rat)/2≤Z.terminalMean i :=
    Z.row_mean scale accepted (Z.reg_mem i)
  have rowMax (i : Fin Z.l) : Z.terminalMean i≤2*(n:Rat) := by
    apply DiffuseOwner.exactMean_le _ scale.wpos _
    intro x
    have xm := List.get_mem (Z.regBlock i) (Fin.cast (Z.regRow i).len.symm x)
    have h := Rat.natCast_le_natCast.mpr (accepted.upper _ (Z.row_member (Z.reg_mem i) xm))
    push_cast at h
    exact h
  have acap : (Z.allowance:Rat)≤5*nu*(n:Rat)/10^8 := by
    unfold allowance
    push_cast
    grind
  have ecap (i : Fin Z.l) : 0≤δ*Z.terminalMean i+(Z.allowance:Rat) ∧
      δ*Z.terminalMean i+(Z.allowance:Rat)≤7*nu*(n:Rat)/10^8 := by
    have low := rowMin i
    have high := rowMax i
    have a := Rat.mul_le_mul_of_nonneg_left high delta.1
    have c := Rat.mul_le_mul_of_nonneg_right delta.2 (show 0≤2*(n:Rat) by grind)
    have z := Rat.mul_nonneg delta.1 (show 0≤Z.terminalMean i by grind)
    have r : 0≤(Z.allowance:Rat) := Rat.natCast_nonneg
    exact ⟨by grind,by grind⟩
  have correction : ((u:Rat)+1/2)*(Z.l:Rat)≤(n:Rat)/100 := by
    have ub := Rat.mul_le_mul_of_nonneg_right uInfo.1 (Rat.natCast_nonneg (a:=Z.l))
    have np : (1:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr scale.npos
    have nuN := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
    have nn2 := Rat.mul_le_mul_of_nonneg_left total' (Rat.le_of_lt nu0)
    have one := Rat.mul_le_mul_of_nonneg_left np (Rat.le_of_lt nu0)
    grind
  have rel : (d:Rat)≤nu*(n:Rat)/10^8 := by
    have bTiny : (b:Rat)≤(n:Rat) := by
      have nNu := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
      grind
    have h := Rat.mul_le_mul_of_nonneg_left bTiny (Rat.le_of_lt nu0)
    grind
  have eachBudget (i : Fin Z.l) :
      δ*Z.terminalMean i+(Z.allowance:Rat)+nu*(n:Rat)/10^6+
        (width n R:Rat)/25+(Z.l:Rat)/2+(d:Rat)≤(rate:Rat) := by
    have e := (ecap i).2
    grind
  have layerBudget (i : Fin Z.l) : let t := Z.terminalMean i
      let e := δ*t+(Z.allowance:Rat)
      0≤e ∧ e≤nu/100*((7:Rat)/20*t)/16 := by
    dsimp only
    have h := Rat.mul_le_mul_of_nonneg_left (rowMin i) (Rat.le_of_lt nu0)
    exact ⟨(ecap i).1,by have e := (ecap i).2; grind⟩
  have clos := N.close
  have cap : 0≤(d:Rat) := Rat.natCast_nonneg
  have roughU : (u:Rat)+(1:Rat)/2≤(b:Rat)/100 := by
    have f := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt b0)
    grind
  refine ⟨by omega,scale.wpos,?_,total,by grind,by grind,N.span,?_,?_,?_,by grind,by grind,
    by grind,by grind,by
      have z : eps=1/1000000 := by decide +kernel
      rw [z]
      grind,
    by grind,?_,by grind,by grind,by grind,roughU,correction,?_,flowCut,eachBudget,layerBudget,?_⟩
  · apply Rat.natCast_le_natCast.mp
    push_cast
    have z := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
    grind
  · obtain ⟨cl,ch⟩ := clos
    grind
  · obtain ⟨cl,ch⟩ := clos
    grind
  · have z := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
    grind
  · have z := show eps=1/1000000 by decide +kernel
    rw [z]
    grind
  · have z := show eps=1/1000000 by decide +kernel
    rw [z]
    grind
  · intro i
    have lo := rowMin i
    have e := (ecap i).2
    have z := Rat.mul_le_mul_of_nonneg_right capNu (Rat.le_of_lt n0)
    grind

end BHPT.SmallCore.Regular.Layout
