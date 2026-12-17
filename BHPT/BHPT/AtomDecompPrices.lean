module
public import BHPT.AtomDecompTips
public import BHPT.AtomPolylogGeometry

@[expose] public section

/-! Explicit natural-number scales for the two *different* dyadic
choices. In particular the ordinary cutoff is much SMALLER than K:
special incidences are charged at lowCut, not just counted. -/

namespace BHPT.AtomPrep.Decomp
open PinMerge

def lowLevels (w : Nat) := 256*w
def minAtomSize (w l : Nat) := 256*w*(l*2^(lowLevels w))
def hubLevels (w K : Nat) := 2048*(w*K)

def logPower (N : Nat) := (max 2 N.log2)^10

def hubDivisor (w K N : Nat) := 2^(hubLevels w K)*logPower N

def baseCut (w K N : Nat) := N / hubDivisor w K N
def hubQuota (w K N : Nat) := 2*hubDivisor w K N
def topCut (w K N : Nat) := baseCut w K N*2^(hubLevels w K)

def anchorCutoff (w K : Nat) :=
  2^(2+hubLevels w K+powDominanceCutoff (24*(2^(hubLevels w K))^2) 20)

structure AnchorScale (w K N : Nat) : Prop where
  large : K≤baseCut w K N
  room : 8*(hubQuota w K N+1)≤baseCut w K N
  cover : N≤baseCut w K N*hubQuota w K N
  overhead : hubLevels w K*topCut w K N≤N
  sparse : topCut w K N*logPower N≤N

theorem scale_at_cutoff (w K N : Nat) (w₀ : 0<w) (big : anchorCutoff w K≤N) :
    AnchorScale w K N := by
  let J := hubLevels w K
  let C := 24*(2^J)^2
  let d := hubDivisor w K N
  let b := baseCut w K N
  have n₀ : N≠0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) big)
  have l : 2+J+powDominanceCutoff C 20≤N.log2 := (Nat.le_log2 n₀).mpr big
  have logtwo : 2≤N.log2 := by omega
  have dd : d=2^J*N.log2^10 := by
    unfold d hubDivisor logPower
    rw [Nat.max_eq_right logtwo]
  have dpos : 0<d := by
    rw [dd]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  have dsmall : 24*d*d≤N := by
    have h := two_pow_dominates_from_cutoff C 20 N.log2 (by omega)
    have g := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.le_succ N.log2) 20)
    have p := Nat.le_trans (Nat.le_trans g h) (Nat.log2_self_le n₀)
    have e : 24*d*d=C*N.log2^20 := by
      rw [dd,show 20=10+10 by rfl,Nat.pow_add]
      unfold C
      rw [Nat.pow_two]
      ac_rfl
    exact e ▸ p
  have dbase : 24*d≤b := (Nat.le_div_iff_mul_le dpos).mpr dsmall
  have bpos : 1≤b := by omega
  have jK : K≤J := by
    have g := Nat.mul_le_mul_right K w₀
    rw [Nat.one_mul] at g
    dsimp [J,hubLevels]
    omega
  have jp : J≤logPower N := by
    have q := Nat.pow_le_pow_right (show 0<N.log2 by omega) (by decide : 1≤10)
    rw [Nat.pow_one] at q
    rw [logPower,Nat.max_eq_right logtwo]
    omega
  have pd : logPower N≤d := by
    have h : 1≤2^J := Nat.pow_pos (by decide)
    have p := Nat.mul_le_mul_right (logPower N) h
    rw [Nat.one_mul] at p
    exact p
  have sparse : topCut w K N*logPower N≤N := by
    rw [topCut,Nat.mul_assoc]
    exact Nat.div_mul_le_self N d
  refine ⟨?_,?_,?_,?_,sparse⟩
  · exact Nat.le_trans jK (Nat.le_trans jp (Nat.le_trans pd (show d≤b by omega)))
  · change 8*(2*d+1)≤b
    omega
  · change N≤b*(2*d)
    have bd : d≤b*d := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right d bpos
    have eq : N%d+d*b=N := Nat.mod_add_div N d
    rw [Nat.mul_comm d b] at eq
    have lt := Nat.mod_lt N dpos
    rw [Nat.mul_left_comm b 2 d]
    omega
  · rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ jp) sparse

namespace Plan
variable {T : Tree} {K : Nat} (D : Plan T K)

/-- Inverse accuracy w means that the target fraction is 1/w. -/
structure Priced (w N l : Nat) : Prop where
  lower : baseCut w K N≤D.hubCut
  upper : D.hubCut≤topCut w K N
  ordinary : l≤D.lowCut
  low : 256*w*D.lowCut≤K
  hubCount : D.topology.hubs.length≤hubQuota w K N
  hubPins : ∀ p∈D.topology.hubs, baseCut w K N ≤ 2*(D.topology.pins p).length
  exceptional : 16*w*(K*D.topology.exceptionalCharge)≤N
  newWeighted : 8*w*(D.lowCut*D.topology.newOrder.length)≤N
  linksWeighted : 4*w*(D.lowCut*D.topology.linkCount)≤N
  excludedTips : 4*w*(2*D.topology.skeleton.length+2*D.topology.newOrder.length)≤N

/-- The K-weighted exceptional sites and L-weighted new links are
both small. No stage chooses K after seeing this particular tree. -/
theorem priced_plan (T : Tree) (r : Fin T.order) (K w N l : Nat)
    (wpos : 0<w) (lpos : 0<l) (capacity : minAtomSize w l≤K)
    (big : anchorCutoff w K≤N) (fits : T.order≤N) :
    ∃ P : Plan T K,P.root=r ∧ P.Priced w N l := by
  let J := hubLevels w K
  let j := lowLevels w
  have S := scale_at_cutoff w K N wpos big
  have kpos : 0<K := Nat.lt_of_lt_of_le
    (show 0<minAtomSize w l from Nat.mul_pos (Nat.mul_pos (by decide) wpos)
      (Nat.mul_pos lpos (Nat.pow_pos (by decide)))) capacity
  have wk : 0<w*K := Nat.mul_pos wpos kpos
  have jpos : 0<j := Nat.mul_pos (by decide) wpos
  have Jlarge : 2048≤J := by unfold J hubLevels; omega
  obtain ⟨P,root,bot,top,hlo,hhi,hub,low⟩ := Plan.choose T K r (baseCut w K N) J l j
    (by omega) jpos
  let H := P.hubCut
  let L := P.lowCut
  let a := P.topology.hubs.length
  let s := P.sizeCuts.marks.length
  let h := (aboveDegree T L).length
  let m := P.topology.newOrder.length
  have eN : T.size≤N := by have t := T.order_eq_size_add_one; omega
  have budget : 256*w*L≤K := Nat.le_trans (Nat.mul_le_mul_left _ hhi) capacity
  have lk : L≤K := Nat.le_trans (by simpa only [Nat.one_mul] using
    (Nat.mul_le_mul_right L (show 1≤256*w by omega))) budget
  have kh : K≤H := Nat.le_trans S.large bot
  have lH := Nat.le_trans lk kh
  have hpos : 0<H := Nat.lt_of_lt_of_le kpos kh
  have l₀ : 1≤L := Nat.le_trans lpos hlo
  have hJ : J*(H*(a+1)) ≤ 5*N := by
    have h1 : J*H≤N := Nat.le_trans (Nat.mul_le_mul_left J top) S.overhead
    have h2 : J*(H*a)≤4*T.size := hub
    rw [Nat.mul_succ,Nat.mul_add]
    omega
  have p0 : 256*w*(K*(H*(a+1)))≤N := by
    have z : 5*(256*w*K)≤J := by
      rw [Nat.mul_assoc 256 w K]
      dsimp [J,hubLevels]
      omega
    have u := Nat.le_trans (Nat.mul_le_mul_right (H*(a+1)) z) hJ
    rw [Nat.mul_assoc 5,Nat.mul_assoc (256*w)] at u
    omega
  have p1 : 256*w*(H*(a+1))≤N := by
    apply Nat.le_trans _ p0
    apply Nat.mul_le_mul_left
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (H*(a+1)) kpos
  have all : H*(a+1)≤N :=
    Nat.le_trans (by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (H*(a+1)) (show 1≤256*w by omega)) p1
  have count : a≤hubQuota w K N := by
    have h1 : H*a≤H*(a+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : N≤H*hubQuota w K N :=
      Nat.le_trans S.cover (Nat.mul_le_mul_right _ bot)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 (Nat.le_trans all h2)) hpos
  have pin : 8*(P.topology.hubs.length+1)≤P.hubCut := by
    have room := S.room
    change a≤hubQuota w K N at count
    change 8*(a+1)≤H
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.succ_le_succ count)) (Nat.le_trans room bot)
  have p2 : 256*w*(L*(a+1))≤N := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lH)) p1
  have p3 : 256*w*(L*s)≤N := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right s (Nat.le_trans budget (Nat.le_succ _)))
      (Nat.le_trans P.prune_bound fits)
  have p4 : 256*w*(L*h)≤4*N :=
    Nat.le_trans low (Nat.mul_le_mul_left _ eN)
  have p5 : 256*w*(L*m)≤26*N := by
    have base : m≤16*(a+1)+2*(s+h) := P.new_bound
    have q := Nat.mul_le_mul_left (256*w) (Nat.mul_le_mul_left L base)
    rw [Nat.mul_add L,Nat.mul_left_comm L 16,Nat.mul_left_comm L 2,Nat.mul_add L s,
      Nat.mul_add (256*w),Nat.mul_left_comm (256*w) 16,Nat.mul_left_comm (256*w) 2,
      Nat.mul_add (256*w)] at q
    omega
  have p6 : 8*w*(L*m)≤N := by
    rw [Nat.mul_assoc 256] at p5
    rw [Nat.mul_assoc 8]
    omega
  refine ⟨P,root,bot,top,hlo,budget,count,fun p hp =>
    Nat.le_trans bot (P.pin_lower hp pin),?_,p6,?_,?_⟩
  · have e : K*P.topology.exceptionalCharge≤K*(H*(8*(a+1))) :=
      Nat.mul_le_mul_left _ P.exceptional_bound
    rw [Nat.mul_left_comm H 8,Nat.mul_left_comm K 8] at e
    have z := Nat.mul_le_mul_left (16*w) e
    rw [Nat.mul_left_comm (16*w) 8,Nat.mul_assoc 16] at z
    rw [Nat.mul_assoc 256] at p0
    rw [Nat.mul_assoc 16] at z ⊢
    omega
  · change 4*w*(L*P.topology.linkCount)≤N
    have e : P.topology.linkCount≤2*m := P.links_bound
    have z := Nat.mul_le_mul_left (4*w) (Nat.mul_le_mul_left L e)
    rw [Nat.mul_left_comm L 2,Nat.mul_left_comm (4*w) 2,Nat.mul_assoc 4] at z
    rw [Nat.mul_assoc 8] at p6
    rw [Nat.mul_assoc 4] at z ⊢
    omega
  · have sk : P.topology.skeleton.length≤4*(a+1) := P.skeleton_bound
    have b₁ : 256*w*(a+1)≤N := by
      apply Nat.le_trans _ p2
      apply Nat.mul_le_mul_left
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a+1) l₀
    have b₂ : 256*w*m≤26*N := by
      apply Nat.le_trans _ p5
      apply Nat.mul_le_mul_left
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right m l₀
    have z := Nat.mul_le_mul_left w sk
    rw [Nat.mul_left_comm w 4] at z
    rw [Nat.mul_assoc 256] at b₁
    rw [Nat.mul_assoc 256] at b₂
    change 4*w*(2*P.topology.skeleton.length+2*m)≤N
    rw [Nat.mul_assoc 4,Nat.mul_add w,Nat.mul_left_comm w 2,Nat.mul_left_comm w 2 m]
    omega

end Plan
end BHPT.AtomPrep.Decomp
