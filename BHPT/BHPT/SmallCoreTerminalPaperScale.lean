module
public import BHPT.SmallCoreTerminalCoarseScale

@[expose] public section

/-! One explicit effective order for the original VL Paper parameters.
This is intentionally not the optimized paper cutoff. -/
namespace BHPT.SmallCore.Regular.Paper
open SafePairs SafePairs.Native BlockEligibility

def terminalCutoff := max (orderBound R) (2*BlockClass.blockQ R*10^120)

def terminalNear := gap (10^20)
def terminalFar := gap κ

theorem terminalFar_pos : 0<terminalFar := by decide +kernel
theorem terminalNear_pos : 0<terminalNear := by decide +kernel

theorem terminalFar_le_near : terminalFar≤terminalNear := by decide +kernel

set_option maxRecDepth 2500 in
set_option maxHeartbeats 300000 in
theorem terminal_base_scale {n : Nat} {β : Rat}
    (large : terminalCutoff≤n) (scale : Scale n R δ)
    (nu : Rat) (lo : terminalFar≤nu) (hi : nu≤terminalNear)
    (bcap : β≤nu/(10:Rat)^8) (d : Nat) (dCap : (d:Rat)≤(width n R:Rat)*gap (10^300)) :
    0<nu ∧ nu≤1/1000000 ∧ (10:Rat)^9≤nu*(width n R:Rat) ∧
      (width n R:Rat)≤nu*(n:Rat)/(10:Rat)^8 ∧ β≤nu/(10:Rat)^8 ∧
      (0≤δ ∧ δ≤nu/(10:Rat)^8) ∧ (d:Rat)≤nu*(width n R:Rat)/(10:Rat)^10 := by
  have nu0 : 0<nu := by have h := terminalFar_pos; grind
  have q0 : 0<BlockClass.blockQ R := BlockClass.blockQ_pos scale.Rpos
  have wide : 10^120≤width n R := by
    unfold width evenBlock
    have grow : 2*BlockClass.blockQ R*10^120≤n := Nat.le_trans (Nat.le_max_right ..) large
    have each : (10:Nat)^120≤n/(2*BlockClass.blockQ R) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [Nat.mul_comm])
    exact Nat.le_trans each (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  have wb := Rat.natCast_le_natCast.mpr wide
  have nearly : (10:Rat)^120≤(width n R:Rat) := by push_cast at wb; exact wb
  have small : R*width n R≤n :=
    Nat.le_trans (Nat.mul_le_mul_right _ scale.many) (evenBlock_mul_le _ _)
  have smallRat := Rat.natCast_le_natCast.mpr small
  push_cast at smallRat
  have Rg : (10:Rat)^8≤terminalFar*(R:Rat) := by decide +kernel
  have lowWide := Rat.mul_le_mul_of_nonneg_left nearly (Rat.le_of_lt nu0)
  have goodWide := Rat.mul_le_mul_of_nonneg_right lo (show 0≤(10:Rat)^120 by decide +kernel)
  have giant : 10^9≤terminalFar*(10:Rat)^120 := by decide +kernel
  have nice : (width n R:Rat)≤nu*(n:Rat)/(10:Rat)^8 := by
    apply le_div_from_mul (show 0<(10:Rat)^8 by decide +kernel)
    have lhs := Rat.mul_le_mul_of_nonneg_left Rg (Rat.natCast_nonneg (a:=width n R))
    have mid := Rat.mul_le_mul_of_nonneg_left smallRat (Rat.le_of_lt terminalFar_pos)
    have rhs := Rat.mul_le_mul_of_nonneg_right lo (Rat.natCast_nonneg (a:=n))
    grind
  have delta : δ≤nu/(10:Rat)^8 := by
    have a : δ*(10:Rat)^8≤terminalFar := by decide +kernel
    apply le_div_from_mul (show 0<(10:Rat)^8 by decide +kernel)
    exact Rat.le_trans a lo
  have dBound : (d:Rat)≤nu*(width n R:Rat)/(10:Rat)^10 := by
    have a : gap (10^300)*(10:Rat)^10≤terminalFar := by decide +kernel
    apply le_div_from_mul (show 0<(10:Rat)^10 by decide +kernel)
    have lift := Rat.mul_le_mul_of_nonneg_right a (Rat.natCast_nonneg (a:=width n R))
    have dl := Rat.mul_le_mul_of_nonneg_right dCap (show 0≤(10:Rat)^10 by decide +kernel)
    have lo' := Rat.mul_le_mul_of_nonneg_right lo (Rat.natCast_nonneg (a:=width n R))
    grind
  exact ⟨nu0,Rat.le_trans hi (by decide +kernel),Rat.le_trans giant (Rat.le_trans goodWide lowWide),
    nice,bcap,⟨by decide +kernel,delta⟩,dBound⟩

private theorem mean_shift (n : Nat) (nu s v t : Rat) (_n0 : 0<n)
    (_nu0 : 0<nu) (big : (10:Rat)^9≤nu*(n:Rat))
    (fringe : 0≤s ∧ s≤3*nu*(n:Rat)/(10:Rat)^8)
    (size : v+s=2*(n:Rat)+1)
    (tlo : (n:Rat)-(s+1)≤t) (thi : t≤(n:Rat)+(s+1)) :
    -nu*(n:Rat)/(10:Rat)^7≤v/2-t ∧ v/2-t≤nu*(n:Rat)/(10:Rat)^7 := by
  have F := fringe.2
  have Fn := fringe.1
  exact ⟨by grind,by grind⟩

theorem terminal_far_coarse_profile {g m n p R' : Nat} {F : Family g} {D : List (Fin g)}
    {δ' β nu : Rat} (A : Far F D n m R' δ' β nu p) (S : SortedInput F n m)
    (scale : Scale n R' δ') (total : m+1+p=2*n+1)
    (far : ∀ x,(load F m x:Rat)≤(2-nu)*(n:Rat)) (d : Nat)
    (pos : 0<nu) (tiny : nu≤1/1000000) (amp : (10:Rat)^9≤nu*(width n R':Rat))
    (slim : (width n R':Rat)≤nu*(n:Rat)/(10:Rat)^8) (fee : β≤nu/(10:Rat)^8)
    (δ0 : 0≤δ' ∧ δ'≤nu/(10:Rat)^8) (little : (d:Rat)≤nu*(width n R':Rat)/(10:Rat)^10) :
    A.plan.TerminalCoarse nu d := by
  let Z := A.plan
  let B := width n R'
  refine ⟨pos,tiny,total,amp,slim,fee,δ0,?_,?_,little⟩
  all_goals
    have n0 := Rat.natCast_pos.mpr scale.npos
    have fresh := congrArg (fun x : Nat => (x:Rat)) (Z.terminal_primary_count total)
    push_cast at fresh
    have fg := Z.fringe_bound
    have f0 : 0≤(Z.fringeLabels.length:Rat) := Rat.natCast_nonneg
    have capF := Rat.mul_le_mul_of_nonneg_right fee (Rat.le_of_lt n0)
    have sCap : (Z.fringeLabels.length:Rat)≤3*nu*(n:Rat)/10^8 := by grind
    have L : (n:Rat)≤(B:Rat)*(Z.l:Rat) := by
      change (Z.l:Rat)*(B:Rat)+(Z.fringeLabels.length:Rat)=2*(n:Rat)+1 at fresh
      have low := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
      grind
  · have lp : 0<Z.l := by
      by_cases a : Z.l=0
      · have f := scale.npos
        simp [a] at L
        grind
      · exact Nat.pos_of_ne_zero a
    have posDen : 0<(B:Rat)*(Z.l:Rat) := by grind
    have low : (m+1)*n≤totalEdges A.joined.family := by rw [A.joined.total]; exact S.lower
    have hi : totalEdges A.joined.family≤(m+1)*n+n := by
      rw [A.joined.total]
      have a := S.upper
      rw [Nat.add_mul,Nat.one_mul] at a
      omega
    have sizes : ∀ x,(A.joined.family x).size≤2*n := fun x => A.joined.edges x ▸ (S.band x).2
    have bound := Z.terminal_physical_mean scale lp low hi sizes
    let t := rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)
    let s := (Z.fringeLabels.length:Rat)
    let O := (Z.terminalOmitted.length:Rat)
    let den := (B:Rat)*(Z.l:Rat)
    have Q : O≤s := by
      unfold O s Layout.terminalOmitted Layout.fringeLabels Layout.activeFringe
      simp only [List.length_append,List.length_map,List.length_finRange,Rat.natCast_add]
      have p0 := Rat.natCast_nonneg (a:=p)
      grind
    have denEq : den+s=2*(n:Rat)+1 := by unfold den s; grind
    have a := Rat.mul_le_mul_of_nonneg_left L (show 0≤O by exact Rat.natCast_nonneg)
    have b := Rat.mul_le_mul_of_nonneg_left L (show 0≤O+1 by have h : 0≤O := Rat.natCast_nonneg; grind)
    have loss1 := div_le_from_mul posDen (show O*(n:Rat)≤O*den from a)
    have loss2 := div_le_from_mul posDen (show (O+1)*(n:Rat)≤(O+1)*den from b)
    have big : (10:Rat)^9≤nu*(n:Rat) := by
      have small : (B:Rat)≤(n:Rat) := by
        have nuN := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
        change (B:Rat)≤nu*(n:Rat)/10^8 at slim
        grind
      exact Rat.le_trans amp (Rat.mul_le_mul_of_nonneg_left small (Rat.le_of_lt pos))
    change -nu*(n:Rat)/10^7≤den/2-t ∧ den/2-t≤nu*(n:Rat)/10^7
    change (n:Rat)-O*(n:Rat)/den≤t ∧ t≤(n:Rat)+(O+1)*(n:Rat)/den at bound
    exact mean_shift n nu s den t scale.npos pos big ⟨f0,sCap⟩ denEq (by grind) (by grind)
  · intro i j
    have pairSpan := Z.terminal_mean_pair_span scale ((1-nu/2)*(n:Rat))
      (fun x y => by rw [A.joined.edges,A.joined.edges]; exact sorted_far_load_span S (by grind) far x y) i j
    have rem : (Z.fringeLabels.length:Rat)≤(1:Rat)/100*nu*(n:Rat) := by
      have nn := Rat.mul_nonneg (Rat.le_of_lt pos) (Rat.le_of_lt n0)
      grind
    have est := far_span nu (n:Rat) ((Z.l:Rat)*(B:Rat)) (Z.fringeLabels.length:Rat)
      (Rat.le_of_lt pos) (by grind) (Rat.le_of_lt n0) rem fresh
    have right := Rat.mul_le_mul_of_nonneg_right
      (show (1:Rat)/2-(6:Rat)/25*nu≤1/2-nu/5 by grind)
      (show 0≤(Z.l:Rat)*(B:Rat) by exact Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    exact Rat.le_trans pairSpan (Rat.le_trans est right)

theorem terminal_near_coarse_profile {g m n k p R' : Nat} {F : Family g} {D : List (Fin g)}
    {δ' β nu gap0 : Rat} (A : Near F D n m R' k δ' β p)
    (scale : Scale n R' δ') (total : m+1+p=2*n+1)
    (lo : ∀ x,(1-gap0)*(n:Rat)≤((primary F A.origins x).size:Rat))
    (hi : ∀ x,((primary F A.origins x).size:Rat)≤(n:Rat))
    (gapTiny : gap0≤nu/(10:Rat)^8) (d : Nat)
    (pos : 0<nu) (tiny : nu≤1/1000000) (amp : (10:Rat)^9≤nu*(width n R':Rat))
    (slim : (width n R':Rat)≤nu*(n:Rat)/(10:Rat)^8) (fee : β≤nu/(10:Rat)^8)
    (δ0 : 0≤δ' ∧ δ'≤nu/(10:Rat)^8) (little : (d:Rat)≤nu*(width n R':Rat)/(10:Rat)^10) :
    A.plan.TerminalCoarse nu d := by
  let Z := A.plan
  let B := width n R'
  have n0 := Rat.natCast_pos.mpr scale.npos
  have fresh := congrArg (fun x : Nat => (x:Rat)) (Z.terminal_primary_count total)
  push_cast at fresh
  have fg := Z.fringe_bound
  have f0 : 0≤(Z.fringeLabels.length:Rat) := Rat.natCast_nonneg
  have capF := Rat.mul_le_mul_of_nonneg_right fee (Rat.le_of_lt n0)
  have sCap : (Z.fringeLabels.length:Rat)≤3*nu*(n:Rat)/10^8 := by grind
  have Dlo : (n:Rat)≤(Z.l:Rat)*(B:Rat) := by
    change (Z.l:Rat)*(B:Rat)+(Z.fringeLabels.length:Rat)=2*(n:Rat)+1 at fresh
    have low := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
    grind
  have lp : 0<Z.l := by
    by_cases a : Z.l=0
    · simp [a] at Dlo
      grind
    · exact Nat.pos_of_ne_zero a
  have nearGap := Rat.mul_le_mul_of_nonneg_right gapTiny (Rat.le_of_lt n0)
  have ne := Z.terminal_mean_near_average scale gap0 lo hi lp
  have nuN := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
  have big : (10:Rat)^9≤nu*(n:Rat) := by
    have bn : (B:Rat)≤(n:Rat) := by
      change (B:Rat)≤nu*(n:Rat)/10^8 at slim
      grind
    exact Rat.le_trans amp (Rat.mul_le_mul_of_nonneg_left bn (Rat.le_of_lt pos))
  refine ⟨pos,tiny,total,amp,slim,fee,δ0,?_,?_,little⟩
  · let t := rowMass (List.finRange Z.l) Z.terminalMean/(Z.l:Rat)
    let s := (Z.fringeLabels.length:Rat)
    let den := (B:Rat)*(Z.l:Rat)
    have eq : den+s=2*(n:Rat)+1 := by unfold den s; grind
    change -nu*(n:Rat)/10^7≤den/2-t ∧ den/2-t≤nu*(n:Rat)/10^7
    change (1-gap0)*(n:Rat)≤t ∧ t≤(n:Rat) at ne
    exact ⟨by grind,by grind⟩
  · intro i j
    have a := (Z.terminal_mean_near_band scale gap0 lo hi i).2
    have c := (Z.terminal_mean_near_band scale gap0 lo hi j).1
    have q : (0:Rat)≤1/2-nu/5 := by grind
    have f := Rat.mul_le_mul_of_nonneg_left Dlo q
    grind

theorem terminal_far_numeric_profile {g m n p : Nat} {F : Family g} {D : List (Fin g)}
    (A : Far F D n m R δ farRate terminalFar p) (S : SortedInput F n m)
    (scale : Scale n R δ) (large : terminalCutoff≤n) (total : m+1+p=2*n+1)
    (far : ∀ x,(load F m x:Rat)≤(2-terminalFar)*(n:Rat))
    (d : Nat) (charge : (d:Rat)≤(width n R:Rat)*gap (10^300)) :
    A.plan.TerminalCoarse terminalFar d := by
  obtain ⟨pos,tiny,amp,slim,fee,δ0,little⟩ :=
    terminal_base_scale large scale terminalFar (Rat.le_refl) terminalFar_le_near
      (β:=farRate) (by decide +kernel) d charge
  exact terminal_far_coarse_profile A S scale total far d pos tiny amp slim fee δ0 little

theorem terminal_near_numeric_profile {g m n p : Nat} {F : Family g} {D : List (Fin g)}
    (A : Near F D n m R κ δ nearRate p) (S : SortedInput F n m)
    (scale : Scale n R δ) (large : terminalCutoff≤n) (total : m+1+p=2*n+1)
    (d : Nat) (charge : (d:Rat)≤(width n R:Rat)*gap (10^300)) :
    A.plan.TerminalCoarse terminalNear d := by
  obtain ⟨pos,tiny,amp,slim,fee,δ0,little⟩ :=
    terminal_base_scale large scale terminalNear terminalFar_le_near (Rat.le_refl)
      (β:=nearRate) (by decide +kernel) d charge
  have lbound (x : Fin (m+1)) :
      (1-terminalFar)*(n:Rat)≤((primary F A.origins x).size:Rat) := by
    have a := Rat.natCast_lt_natCast.mpr (A.large x)
    push_cast at a
    have kp : 0<(κ:Rat) := by decide +kernel
    apply Rat.le_of_mul_le_mul_left _ kp
    have nuK : terminalFar*(κ:Rat)=1 := by decide +kernel
    change (κ:Rat)*(n:Rat)<(κ:Rat)*((primary F A.origins x).size:Rat)+(n:Rat) at a
    rw [←Rat.mul_assoc,Rat.mul_comm (κ:Rat) (1-terminalFar),Rat.sub_eq_add_neg,Rat.add_mul,
      Rat.neg_mul,nuK,Rat.one_mul,Rat.add_mul,Rat.neg_mul,Rat.one_mul]
    grind
  have upper (x : Fin (m+1)) : ((primary F A.origins x).size:Rat)≤(n:Rat) :=
    Rat.natCast_le_natCast.mpr (S.bounded (A.origins.first x))
  exact terminal_near_coarse_profile A scale total lbound upper (by decide +kernel) d
    pos tiny amp slim fee δ0 little

end BHPT.SmallCore.Regular.Paper
