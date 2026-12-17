module
public import BHPT.AtomDecompGforced

@[expose] public section

namespace BHPT.AtomPrep.Decomp

namespace Forced
variable {T : Tree} {K : Nat} (D : Forced T K)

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
theorem priced_plan (T : Tree) (E : List (Fin T.order)) (small : E.length≤2)
    (r : Fin T.order) (K w N l : Nat)
    (wpos : 0<w) (lpos : 0<l) (capacity : minAtomSize w l≤K)
    (big : anchorCutoff w K≤N) (fits : T.order≤N) :
    ∃ P : Forced T K,P.seeds=E ∧ P.root=r ∧ P.Priced w N l := by
  let J := hubLevels w K
  let j := lowLevels w
  have S := scale_at_cutoff w K N wpos big
  have kpos : 0<K := Nat.lt_of_lt_of_le
    (show 0<minAtomSize w l from Nat.mul_pos (Nat.mul_pos (by decide) wpos)
      (Nat.mul_pos lpos (Nat.pow_pos (by decide)))) capacity
  have wk : 0<w*K := Nat.mul_pos wpos kpos
  have jpos : 0<j := Nat.mul_pos (by decide) wpos
  have Jlarge : 2048≤J := by unfold J hubLevels; omega
  obtain ⟨Q,root,bot,top,hlo,hhi,hub,low⟩ := Plan.choose T K r (baseCut w K N) J l j
    (by omega) jpos
  let P := add Q E small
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
  have hJ : J*(H*(a+3)) ≤ 7*N := by
    have h1 : J*H≤N := Nat.le_trans (Nat.mul_le_mul_left J top) S.overhead
    have h2 : J*(H*a)≤4*T.size := hub
    rw [Nat.mul_add H,Nat.mul_comm H 3,Nat.mul_add J,Nat.mul_left_comm J 3]
    omega
  have p0 : 256*w*(K*(H*(a+3)))≤N := by
    have z : 7*(256*w*K)≤J := by
      rw [Nat.mul_assoc 256 w K]
      dsimp [J,hubLevels]
      omega
    have u := Nat.le_trans (Nat.mul_le_mul_right (H*(a+3)) z) hJ
    rw [Nat.mul_assoc 7,Nat.mul_assoc (256*w)] at u
    omega
  have p1 : 256*w*(H*(a+3))≤N := by
    apply Nat.le_trans _ p0
    apply Nat.mul_le_mul_left
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (H*(a+3)) kpos
  have all : H*(a+3)≤N :=
    Nat.le_trans (by simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (H*(a+3)) (show 1≤256*w by omega)) p1
  have count : a+3≤hubQuota w K N := by
    have h2 : N≤H*hubQuota w K N :=
      Nat.le_trans S.cover (Nat.mul_le_mul_right _ bot)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans all h2) hpos
  have pin : 8*(P.topology.hubs.length+3)≤P.hubCut := by
    have room := S.room
    change 8*(a+3)≤H
    exact Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans count (Nat.le_succ _))) (Nat.le_trans room bot)
  have p2 : 256*w*(L*(a+3))≤N := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ lH)) p1
  have p3 : 256*w*(L*s)≤N := by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right s (Nat.le_trans budget (Nat.le_succ _)))
      (Nat.le_trans P.prune_bound fits)
  have p4 : 256*w*(L*h)≤4*N :=
    Nat.le_trans low (Nat.mul_le_mul_left _ eN)
  have p5 : 256*w*(L*m)≤26*N := by
    have base : m≤16*(a+3)+2*(s+h) := P.new_bound
    have q := Nat.mul_le_mul_left (256*w) (Nat.mul_le_mul_left L base)
    rw [Nat.mul_add L,Nat.mul_left_comm L 16,Nat.mul_left_comm L 2,Nat.mul_add L s,
      Nat.mul_add (256*w),Nat.mul_left_comm (256*w) 16,Nat.mul_left_comm (256*w) 2,
      Nat.mul_add (256*w)] at q
    omega
  have p6 : 8*w*(L*m)≤N := by
    rw [Nat.mul_assoc 256] at p5
    rw [Nat.mul_assoc 8]
    omega
  refine ⟨P,rfl,root,bot,top,hlo,budget,Nat.le_trans (show a≤a+3 by omega) count,fun p hp =>
    Nat.le_trans bot (P.pin_lower hp pin),?_,p6,?_,?_⟩
  · have e : K*P.topology.exceptionalCharge≤K*(H*(8*(a+3))) :=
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
  · have sk : P.topology.skeleton.length≤4*(a+3) := P.skeleton_bound
    have b₁ : 256*w*(a+3)≤N := by
      apply Nat.le_trans _ p2
      apply Nat.mul_le_mul_left
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a+3) l₀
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

end Forced
end BHPT.AtomPrep.Decomp
