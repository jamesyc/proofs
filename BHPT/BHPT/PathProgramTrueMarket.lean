module
public import BHPT.PathProgramBMarket
public import BHPT.PathProgramRealB
public import BHPT.PathCaseCSweep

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



variable {G : PColorScale}

def seatRate (i : Fin g) : Rat := (A.quota i:Rat)/V

theorem seat_floor (i : Fin g) : baseSeat U≤A.seatRate i := by
  have den : 0<V := Rat.natCast_pos.mpr (Nat.succ_pos _)
  apply Rat.le_of_mul_le_mul_right _ den
  rw [seatRate,Rat.div_mul_cancel (Rat.ne_of_gt den)]
  exact Rat.le_trans (low_seat_big U A.big) (Rat.natCast_le_natCast.mpr (A.quota_bounds i).1)
theorem post_fee {z a δ : Rat} (a0 : 0<a) (tiny : δ≤a/2) (scale : 64*a≤z)
    (r u col PC : Nat) (pc : ((PC+2:Nat):Rat)≤z*V)
    (edge : a*V+2*(r:Rat)+2*(u:Rat)+4≤z*V)
    (mask : 2*(col:Rat)≤z*V) :
    let e := max (r+(PC+twoPay N z+1)) (max (u+2) (col+(PC+twoPay N z+1)))
    (9*(2*a)+δ)*V+9+((9*e:Nat):Rat) ≤ 64*z*V ∧ (e:Rat)≤4*z*V := by
  intro e
  have pos : 0<V:=Rat.natCast_pos.mpr (Nat.succ_pos _)
  have pa := Rat.mul_pos a0 pos
  have pt := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt pos)
  have pz := Rat.mul_le_mul_of_nonneg_right scale (Rat.le_of_lt pos)
  have r0:=Rat.natCast_nonneg (a:=r)
  have u0:=Rat.natCast_nonneg (a:=u)
  have q : (twoPay N z:Rat)≤z*V+1 := Rat.le_of_lt (natCeil_between _ (by grind only : 0≤z*V)).2
  rw [Rat.natCast_add,Rat.natCast_ofNat] at pc
  have h : (e:Rat)≤4*z*V := by
    unfold e
    simp only [Nat.max_def]
    split <;> try split
    all_goals simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind only
  refine ⟨?_,h⟩
  rw [Rat.natCast_mul,Rat.natCast_ofNat]; grind only

variable {allow : Fin g→Fin (hostOrder n)→Bool}
    {Paint : BulkPaint (hostOrder n) g 5} {X : List (P3Read (hostOrder n) g 5)} {keep : BulkKeep (hostOrder n) g}
    (H : P3Outer (A.S.rawSkeletonRoster A.X allow) A.noSpine
      (fullRawMenu A.rows.first A.rows.second A.rows.third A.firstUnique A.secondUnique A.thirdUnique
        A.rows.rows A.rows.distinct)
      Paint X δ G.reserve G.broad (A.quotaRate a) keep)
    (E : Exterior A.C n) (Z : A.deck.batch.Ports E) (W : A.TrimBooks a (raw H.tape) E Z)
    {z : Rat} (R : LeafRoster.BReceipt (L:=A.deck.batch.roster E Z) (H:=E.residual)
      (OddActual.allEnds E) (2*(A.X.columnCap+1)) (twoPay (hostOrder n) z))

local notation "M" => A.X.columnCap
local notation "e₀" => (edgeDebit n a+2*(M*Sk))
local notation "s₀" => (Sk+surplus a n)
local notation "c₀" => (M+4*U.u*surplus a n)

noncomputable def actual_prices (c0 : 0<c) (prices : PathPrices U n a ζ G) (a0 : 0<a)
    (sm : a≤pathLower U)
    (upper : ∀ x,E.residual.degree x≤(rawGraph (raw H.tape)).degree x+edgeDebit n a)
    (trim : A.TrimBooks a (raw H.tape) E Z) : BPrices H R (pathRatio U n) A.seatRate (2*a) := by
  have p0 : 0≤G.reserve ∧ G.reserve≤1 :=
    ⟨Rat.le_of_lt G.q0,by have := G.leftKeep_pos; unfold PColorScale.reserve;grind only⟩
  have p1 : 0≤pathRatio U n ∧ pathRatio U n≤1 := by
    have := (primary_floor_ranges c0).2.2.2.2.2.1
    have e := G.margin
    rw [prices.delta,prices.path] at e
    have l : pathRatio U n=G.reserve+2*a := by rw [PColorScale.reserve,prices.path,prices.slack];grind only
    simp only [Rat.div_def] at e
    grind only
  have s0 (i) : 0≤A.quotaRate a i ∧ A.quotaRate a i≤1 := by
    have := A.rate_bounds prices a0 sm i
    have b := G.rightKeep_pos
    grind only
  have h (i) : A.quotaRate a i=A.seatRate i+a := rfl
  have s1 (i) : 0≤A.seatRate i ∧ A.seatRate i≤1 := by
    have := A.seat_floor i
    have q := base_seat U
    have f := s0 i
    rw [h] at f
    grind only
  refine ⟨Nat.succ_pos _,e₀,s₀,c₀,2,?_,trim.row,?_,A.deck.batch.guest_bound E Z,p0,p1,s0,s1,
    by grind only,?_,?_⟩
  · intro x
    have b := adjacent_edit_bound (rawGraph (raw H.tape)) E.residual x _ (List.nodup_finRange N)
    have t := remainder_degree_close _ _ x _ _ (trim.damage x) (upper x)
    rw [Nat.add_comm] at t
    exact Nat.le_trans b t
  · intro J nd x
    refine Nat.le_trans ?_ (trim.column x)
    exact CPrecharge.Work.countP_sub J (List.finRange g) _ nd (fun _ _=>List.mem_finRange _)
  · rw [PColorScale.reserve,prices.path,prices.slack]
    unfold Box; grind only
  · intro i
    rw [h]
    unfold Box; grind only

include W in
theorem paid_B_market (c0 : 0<c) (prices : PathPrices U n a ζ G) (a0 : 0<a)
    (sm : a≤pathLower U) (close : δ≤a/2) {τ : Rat} {χ : Nat}
    (τ0 : 0<τ) (ta : τ≤a/2) (slack : 64*(U.u:Rat)*a≤z)
    (large : pathScreenCutoff w K χ (pathFreshScale c a) τ≤N)
    (upper : ∀ x,E.residual.degree x≤(rawGraph (raw H.tape)).degree x+edgeDebit n a) :
    BMarket R.residual R.free A.rows.first A.rows.second A.rows.third (pathRatio U n)
      A.seatRate (64*z*V) ∧
    (∃ r : Nat, (r:Rat)≤4*z*V ∧ (∀ x, (edits (List.finRange N) (AdjBit (rawGraph (raw H.tape)) x) (AdjBit R.residual x):Nat) ≤ r) ∧
    (∀ x, (edits (List.finRange g) (fun i=>rawAllowed (raw H.tape) i x)
      (fun i=>R.free i x):Nat) ≤ r)) := by
  obtain ⟨_,tiny,inflow,joint⟩ := A.screen_payment_bounds τ0 ta large slack
  have b : 1≤(U.u:Rat) := Rat.natCast_le_natCast.mpr U.positive.1
  have pa := Rat.mul_pos a0 (Rat.natCast_pos.mpr (by unfold hostOrder;omega : 0<N))
  have big := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt a0)
  have pi := Rat.natCast_nonneg (a:=pathOld w K N M*(2*(M+1)))
  have j := post_fee a0 close (show 64*a≤z by grind only) e₀ s₀ c₀ _ tiny joint (by grind only)
  let D := A.actual_prices H E Z R c0 prices a0 sm upper W
  have e : (D.edit:Rat) ≤ 4*z*V := j.2
  refine ⟨(D.market a (fun _ =>rfl)).weaken j.1,D.edit,e,?_,?_⟩
  · intro x
    exact Nat.le_trans (edits_chain _ _ _ _) (Nat.le_trans (Nat.add_le_add (D.ea x)
      (R.graph_debit x)) (Nat.le_max_left _ _))
  · intro x
    exact Nat.le_trans (edits_chain _ _ _ _) (Nat.le_trans (Nat.add_le_add
      (D.col _ (List.nodup_finRange _) x) (Nat.le_trans (R.free_column_debit x _ (List.nodup_finRange _))
        (R.head_degree x))) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
end BHPT.AtomPrep.Parity.PathOpening
