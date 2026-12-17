module
public import BHPT.PathProgramTrim
public import BHPT.PathProgramParityPay
public import BHPT.PathCaseBudgetB
public import BHPT.PathProgramScreenProduct

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot ParityOrientation
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "Raw" => (fullRawMenu (v:=N) A.rows.first A.rows.second A.rows.third A.firstUnique
  A.secondUnique A.thirdUnique A.rows.rows A.rows.distinct)
local notation "Sk" => (pathSkeleton w K N)
local notation "V" => ((hostOrder n):Rat)


def baseSeat (U : Orders c d h) := ((2*U.u:Nat):Rat)⁻¹

def parityFloor (U : Orders c d h) : Rat := pathLower U * baseSeat U / 4

def lowSeat (U : Orders c d h) (n : Nat) (a : Rat) : Rat :=
  (U.slack n:Rat)/(hostOrder n:Rat)+a

theorem base_seat (U : Orders c d h) : 0<baseSeat U :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos (by decide) U.positive.1))

theorem parity_floor (U : Orders c d h) : 0<parityFloor U :=
  Rat.mul_pos (Rat.mul_pos (path_lower_positive U) (base_seat U)) (by decide +kernel)

theorem low_seat_big (U : Orders c d h) (large : U.threshold≤n) :
    baseSeat U*V≤(U.slack n:Rat) := by
  have f := Rat.natCast_le_natCast.mpr (U.stocks large).slack
  rw [Rat.natCast_mul] at f
  have k := Rat.mul_le_mul_of_nonneg_left f (Rat.le_of_lt (base_seat U))
  rw [←Rat.mul_assoc,baseSeat,Rat.inv_mul_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0<2) U.positive.1))),Rat.one_mul] at k
  exact k

variable {G : PColorScale}

theorem low_seat_bounds (prices : PathPrices U n a ζ G) (a0 : 0<a)
    (sm : a≤pathLower U) (i : Fin g) :
    lowSeat U n a≤A.quotaRate a i ∧ G.reserve * A.quotaRate a i≤1 := by
  have vp : 0<V := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have lo := Rat.natCast_le_natCast.mpr (A.quota_bounds i).1
  have hi := A.rate_bounds prices a0 sm i
  have p : G.reserve≤1 := by have := G.leftKeep_pos;unfold PColorScale.reserve;grind only
  have s := Rat.mul_le_mul_of_nonneg_right p hi.1
  have b := G.rightKeep_pos
  refine ⟨?_,by grind only⟩
  unfold lowSeat quotaRate
  exact Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt (Rat.inv_pos.mpr vp)))

theorem quota_leaf_close (prices : PathPrices U n a ζ G) (a0 : 0<a)
    (sm : a≤pathLower U) (i : Fin A.deck.batch.ids.length) :
    let j := (A.deck.batch.ids.get i).1
    G.reserve*A.quotaRate a j ≤ 1 ∧
    G.reserve*A.quotaRate a j*V ≤ G.reserve*lowSeat U n a*V+2 := by
  intro j
  refine ⟨(A.low_seat_bounds prices a0 sm j).2,?_⟩
  have notJ : j∉A.rows.rows := by
    intro h
    have e := (A.deck.protected_source (A.keep.1 h)).2
    have m : (A.deck.batch.ids.get i).2∈(A.deck.batch.rows j).gone :=
      A.deck.batch.mem_ids.mp (A.deck.batch.ids.get_mem i)
    rw [e] at m
    contradiction
  have vp : 0<V := Rat.natCast_pos.mpr (by unfold hostOrder; omega)
  have c := Rat.natCast_le_natCast.mpr (A.deck.batch.rows j).cap
  rw [Rat.natCast_ofNat] at c
  have f : A.quotaRate a j*V≤lowSeat U n a*V+2 := by
    rw [quotaRate,A.quota_other notJ,lowSeat,Rat.natCast_add,
      Rat.add_mul,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt vp),Rat.div_mul_cancel (Rat.ne_of_gt vp)]
    grind only
  have p : G.reserve≤1 := by have := G.leftKeep_pos;unfold PColorScale.reserve;grind only
  have k := Rat.mul_le_mul_of_nonneg_left f (show 0≤G.reserve from Rat.le_of_lt G.q0)
  grind only

theorem seat_fill {U : Orders c (pathSeed c) h}
    (B : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (prices : PathPrices U n a ζ G)
    (a0 : 0<a) (sm : 4*a≤pathLower U) :
    let r := lowSeat U n a
    0≤r ∧ G.reserve*r≤1 ∧ parityFloor U≤G.reserve*r/2 ∧ parityFloor U*V≤(U.slack n:Rat) := by
  intro r
  have big := B.big
  obtain ⟨lower,_,_,_⟩ := path_rates U c0 big
  have small : pathLower U/2≤G.reserve := by
    rw [PColorScale.reserve,prices.path,prices.slack]
    grind only
  have p : G.reserve≤1 := by have := G.leftKeep_pos;unfold PColorScale.reserve;grind only
  have npos : 0<V := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have base := low_seat_big U big
  have low : baseSeat U≤r := by
    apply Rat.le_of_mul_le_mul_right _ npos
    unfold r lowSeat
    rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt npos)]
    have n := Rat.mul_pos a0 npos
    grind only
  have g0 : 0<g := Nat.lt_of_lt_of_le (by unfold hostOrder;omega) s.lower
  have sm' : a≤pathLower U := by grind only
  have h : r≤G.broad := Rat.le_trans (B.low_seat_bounds prices a0 sm' ⟨0,g0⟩).1
    (B.rate_bounds prices a0 sm' _).2
  have a1 := Rat.le_of_lt (base_seat U)
  have b1 := Rat.le_trans a1 low
  have b2 := Rat.mul_le_mul_of_nonneg_right p b1
  have b3 := G.rightKeep_pos
  have b4 := Rat.mul_le_mul_of_nonneg_right small a1
  have b5 := Rat.mul_le_mul_of_nonneg_left low (show 0≤G.reserve from Rat.le_of_lt G.q0)
  have d := Rat.mul_le_mul_of_nonneg_right p a1
  have b6 : parityFloor U≤baseSeat U := by unfold parityFloor;grind only
  exact ⟨b1,by grind only,by unfold parityFloor;grind only,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right b6 (Rat.le_of_lt npos)) base⟩


local notation "PC" => (2*(A.X.columnCap+1))
local notation "Old" => (pathOld w K N A.X.columnCap)

set_option maxHeartbeats 240000 in
theorem parity_stripe {U : Orders c (pathSeed c) h}
    (B : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c)
    (prices : PathPrices U n a ζ G) (a0 : 0<a) (sm : 4*a≤pathLower U)
    (v2 : 2≤N) (dt : δ<a)
    {allow : Fin g→Fin N→Bool}
    {Paint : BulkPaint N g 5} {X : List (P3Read N g 5)} {keep : BulkKeep N g}
    (H : P3Outer (B.S.rawSkeletonRoster B.X allow) B.noSpine
      (fullRawMenu B.rows.first B.rows.second B.rows.third B.firstUnique B.secondUnique B.thirdUnique
        B.rows.rows B.rows.distinct)
      Paint X δ G.reserve G.broad (B.quotaRate a) keep)
    (E : Exterior B.C n) (Z : B.deck.batch.Ports E) (W : B.TrimBooks a (raw H.tape) E Z)
    (cap : Nat)
    (upper : ∀ x,E.residual.degree x≤(rawGraph (raw H.tape)).degree x+cap) (z : Rat)
    (inflow : a*V+((pathOld w K N B.X.columnCap*(2*(B.X.columnCap+1)):Nat):Rat)+
      2*((B.X.columnCap+4*U.u*surplus a n:Nat):Rat)≤z*V)
    (joint : a*V+2*((cap+2*(B.X.columnCap*Sk):Nat):Rat)+
      2*((Sk+surplus a n:Nat):Rat)+4≤z*V) :
    Stripe (B.deck.batch.roster E Z) E.residual (G.reserve*lowSeat U n a) (z*V) := by
  rw [W.parents]
  have A' : P3Outer (B.S.rawSkeletonRoster B.X Z.ok) (ParityRaw.skipped B.X.skeletonEdges)
      (fullRawMenu B.rows.first B.rows.second B.rows.third B.firstUnique B.secondUnique B.thirdUnique
        B.rows.rows B.rows.distinct) Paint X δ G.reserve G.broad (B.quotaRate a) keep := H.change_allowed Z.ok
  have t := B.seat_fill s c0 prices a0 sm
  have small : a≤pathLower U := by grind only
  refine measured_stripe (B.S.rawSkeletonRoster B.X Z.ok) E.residual B.X.skeletonEdges A' v2 dt (Rat.le_of_lt G.q0)
    (lowSeat U n a) t.1 t.2.1 (fun i=>(B.low_seat_bounds prices a0 small i).1)
    (fun i=>B.quota_leaf_close prices a0 small i) W.shield ?_ 
    (cap+2*(B.X.columnCap*Sk)) (Sk+surplus a n)
    (B.X.columnCap+4*U.u*surplus a n)
    (pathOld w K N B.X.columnCap*(2*(B.X.columnCap+1))) (2*(B.X.columnCap+1)) ?_
    W.row W.column (B.S.raw_skeleton_guest B.X Z.ok)
    (fun x=>Nat.le_trans (B.S.raw_skeleton_parent B.X Z.ok x) (Nat.mul_le_mul_left _ (Nat.le_succ _))) ?_ _ inflow joint
  · change N≤B.deck.batch.ids.length
    rw [B.deck.seats]
    omega
  · intro x
    rw [Nat.add_comm]
    exact remainder_degree_close _ _ x (B.X.columnCap*Sk) cap (W.damage x) (upper x)
  · intro x
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ
      (B.X.physical_skeleton_degree _ B.path_skeleton x))

def edgeDebit (n : Nat) (a : Rat) := natCeil (3*a*(hostOrder n:Rat))

local notation "M" => A.X.columnCap

set_option maxHeartbeats 900000 in
theorem screen_payment_bounds {τ z : Rat} {χ : Nat} (τ0 : 0<τ) (τa : τ≤a/2)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N)
    (slack : 64*(U.u:Rat)*a≤z) :
    ((Sk:Nat):Rat)≤a/2*V ∧ ((2*(M+1)+2:Nat):Rat)≤z*V ∧
    a*V+((pathOld w K N M*(2*(M+1)):Nat):Rat)+
      2*((M+4*U.u*surplus a n:Nat):Rat)≤z*V ∧
    a*V+2*((edgeDebit n a+2*(M*Sk):Nat):Rat)+
      2*((Sk+surplus a n:Nat):Rat)+4≤z*V := by
  obtain ⟨P,S,T,O⟩ := A.screen_static_products τ0 large
  have p : 0<V := Rat.natCast_pos.mpr (by unfold hostOrder;omega)
  have pos := Rat.mul_pos τ0 p
  have e := Rat.mul_le_mul_of_nonneg_right τa (Rat.le_of_lt p)
  have b := Rat.mul_le_mul_of_nonneg_right slack (Rat.le_of_lt p)
  have u : 1≤(U.u:Rat) := Rat.natCast_le_natCast.mpr U.positive.1
  have un := Rat.natCast_nonneg (a:=U.u)
  have m := Rat.natCast_nonneg (a:=M)
  have q : 0<a*V := by grind only
  have k := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt q)
  have two := (natCeil_between (2*a*V) (by grind only)).2
  have three := (natCeil_between (3*a*V) (by grind only)).2
  rw [Rat.natCast_add,Rat.natCast_ofNat] at T
  have ny : (surplus a n:Rat)≤3*a*V := by unfold surplus;grind only
  have usd := Rat.mul_le_mul_of_nonneg_left ny un
  have xy : ((M*Sk:Nat):Rat)+1≤V*τ := by
    rw [pathOld,Rat.natCast_add,Rat.natCast_ofNat] at O
    exact O
  have px : ((pathOld w K N M*(2*(M+1)):Nat):Rat)≤2*(V*τ) := by
    rw [Nat.mul_left_comm,Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  rw [Rat.natCast_mul] at xy
  unfold edgeDebit
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at px ⊢
  refine ⟨by grind only,by grind only,by grind only,by grind only⟩

set_option maxHeartbeats 420000 in
theorem pay_original_B {U : Orders c (pathSeed c) h}
    (B : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c)
    (prices : PathPrices U n a ζ G) (a0 : 0<a) (sm : 4*a≤pathLower U)
    (close : δ≤a/2) {τ z : Rat} {χ : Nat}
    (τ0 : 0<τ) (ta : τ≤a/2) (slack : 64*(U.u:Rat)*a≤z)
    (z0 : 0<z) (small : 64*z≤parityFloor U*parityFloor U*parityFloor U*parityFloor U)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N)
    (huge : parityCut z≤N) (pc : 2*(B.X.columnCap+1)≤(sampleScale N)^2)
    {allow : Fin g→Fin N→Bool}
    {Paint : BulkPaint N g 5} {X : List (P3Read N g 5)} {keep : BulkKeep N g}
    (H : P3Outer (B.S.rawSkeletonRoster B.X allow) B.noSpine
      (fullRawMenu B.rows.first B.rows.second B.rows.third B.firstUnique B.secondUnique B.thirdUnique
        B.rows.rows B.rows.distinct)
      Paint X δ G.reserve G.broad (B.quotaRate a) keep)
    (E : Exterior B.C n) (Z : B.deck.batch.Ports E) (W : B.TrimBooks a (raw H.tape) E Z)
    (upper : ∀ x,E.residual.degree x≤(rawGraph (raw H.tape)).degree x+edgeDebit n a) :
    Nonempty (LeafRoster.BReceipt (L:=B.deck.batch.roster E Z) (H:=E.residual)
      (OddActual.allEnds E) (2*(B.X.columnCap+1)) (twoPay N z)) := by
  obtain ⟨_,tiny,inflow,joint⟩ := B.screen_payment_bounds τ0 ta large slack
  have k := (parity_round z0 huge).1
  have r := B.parity_stripe s c0 prices a0 sm (by omega) (by grind only) H E Z W
    _ upper z inflow joint
  let m := G.reserve * lowSeat U n a / 2
  have e : G.reserve * lowSeat U n a = 2*m := by unfold m;grind only
  rw [e] at r
  have t := B.seat_fill s c0 prices a0 sm
  have u := (U.stocks B.big).available
  have len : (B.deck.batch.roster E Z).count=N+U.slack n := B.deck.seats
  refine pay_stripe z0 (parity_floor U) t.2.2.1 (by have := t.2.1;grind only) small huge
    (Nat.mul_pos (by decide) (Nat.succ_pos _)) pc (by omega) (by omega) ?_ tiny ?_
    (B.deck.batch.guest_bound E Z) r _
  · rw [len,Nat.add_sub_cancel_left]
    exact t.2.2.2
  · rw [W.parents]
    exact fun x=>Nat.le_trans (B.S.raw_skeleton_parent B.X Z.ok x)
      (Nat.mul_le_mul_left _ (Nat.le_succ _))

end BHPT.AtomPrep.Parity.PathOpening
