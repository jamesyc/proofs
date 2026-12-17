module
public import BHPT.PathProgramEndpointReadBudget

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (a0 : 0<a)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
    (extra : List (BulkColumn (hostOrder n) g 5))
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)

variable (C : A.Traced s c0 stock cut fine B T prices l0 lv extra allow excluded rates δ)
local notation "V" => (N:Rat)
local notation "Pnt" => (T.bulkPaint A.Z.steps B.scale)
local notation "U₀" => (BulkGauge.state Pnt C.m.d C.m.k C.m.ω)
local notation "ink" => SColorScale.ink.ordinarySlot
local notation "ω₀" => (raw C.outer.tape)
local notation "R₀" => (A.markMeter B T)
local notation "ρ" => G.jointFloor

variable (D : BulkBoard A.R (hostOrder n) 5) {u t η : Rat} {keep : NativePort (hostOrder n) g→Bool}
   {tests : List (BulkWatch D.job)} {limit : Fin g→Nat}
local notation "M" => (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D)
local notation "Gap" => (V*BulkBoard.meterGap u t ρ δ A.Z.loss η)

variable (cost : D.MarkLedger (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D)
  w limit u t G.jointFloor)
  (Q : D.Built (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D) keep tests η)
  (enrolled : A.rows.markWatches (raw C.outer.tape)
    (D.tagged (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D)) ⊆ tests)
  (pnt : D.paint=T.bulkPaint A.Z.steps B.scale) (col : D.ink.ordinarySlot=SColorScale.ink.ordinarySlot)
  (st : D.status=BulkGauge.state (T.bulkPaint A.Z.steps B.scale) C.m.d C.m.k C.m.ω)
  (tape : D.tape=C.m.σ)

open CPanel Engine
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
variable (Y : A.S.D.Installed (hostOrder n))
  (scope : ScopedActivation (D.policyAt (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D) false)
    (D.policyAt (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D) true)
    D.status D.tape (A.R.table Y.label Y.slotOK Y.edgeOK))
local notation "Clean" => (A.S.expand_clean A.C A.high A.ok)
local notation "Old" => (A.S.exterior_from_scoped A.C A.high A.ok Y D M scope Q)
variable (E : Exterior A.C n)
    (eq : E.image=(A.S.exterior_from_scoped A.C A.high A.ok Y D
      (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D) scope Q).image)
variable (free : Fin g→Fin (hostOrder n)→Bool)


def j0Seat (U : Orders c d h) (n : Nat) : Rat := ((U.slack n+10*U.rows n:Nat):Rat)/(hostOrder n:Rat)

def j2Seat (U : Orders c d h) (n : Nat) : Rat := ((U.slack n+6*U.rows n:Nat):Rat)/(hostOrder n:Rat)

local notation "J0Mass" => (((2*U.rows n*U.middle n:Nat):Rat)/V)
local notation "J1Mass" => (((2*U.long n*U.long n:Nat):Rat)/V)
local notation "J2Mass" => (((2*U.rows n*U.short n:Nat):Rat)/V)
local notation "AllMass" => (((2*U.rows n*U.middle n+2*U.long n*U.long n+2*U.rows n*U.short n:Nat):Rat)/V)

/-- Only endpoint-specific Stage C observations. The free-only and
graph-only tests come independently as deterministic projections of
the same actual B market receipt, not from a second probability draw. -/
structure EndpointReads (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (E : Exterior A.C n) (free : Fin g→Fin N→Bool) (d ξ : Rat) : Prop where
  anchors : ∀ x, Near ((OddActual.anchored E x).length:Rat) AllMass ξ
  j2Anchor : ∀ x,Near ((endIncidence x (allSevenPairs E)):Rat) J2Mass ξ
  j1Anchor : ∀ x,Near ((endIncidence x (((realAddresses A.C).filter (fun a=>decide (a.1∈A.rows.second))).map
    (endsAt E))):Rat) J1Mass ξ
  j2Size : ∀ i,(rawSeven E i).length=if i∈A.rows.third then 2*U.rows n else 0
  j2Adj : ∀ i x,i∈A.rows.third→free i x=true→
    Near (((rawSeven E i).countP (AdjBit E.residual x)):Rat) (2*(U.rows n:Rat)*d) ξ
  j2Mix : ∀ x y,x≠y→
    Near (((List.finRange g).countP (fun i=>decide (x∈rawSeven E i) && free i y)):Rat)
      (J2Mass*j2Seat U n) ξ
  j0Row : ∀ i x,i∈A.rows.first→free i x=true→
    Near (((allRowEnds E i).countP (AdjBit E.residual x)):Rat) (2*(U.rows n:Rat)*d) ξ
  j0Mix : ∀ (x : Fin (hostOrder n)) (Z : List (Fin (hostOrder n))), Z.Nodup → Z.length≤2 → x∉Z →
    Near ((A.rows.first.countP (fun i=>decide (i∈OddActual.anchored E x) && Z.all (free i))):Rat)
      ((j0Seat U n)^Z.length*J0Mass) ξ

include cost enrolled pnt col st tape Y scope eq in
set_option maxHeartbeats 12000000 in
theorem paid_endpoint_reads {z : Rat} (z0 : 0≤z)
    (a0 : 0<a) (as : a≤pathLower U) (small : a≤z) (host : 3≤z*V)
    (path1 : pathRatio U n≤1) (gap : Gap≤z*V)
    (sameRate : rates=A.quotaRate a)
    (away : ∀ i x,free i x=true→¬rosterHome A.X.hub i x)
    {r : Nat} (rsmall : (r:Rat)≤4*z*V)
    (adj : ∀ x,edits (List.finRange N) (AdjBit (rawGraph ω₀) x) (AdjBit E.residual x)≤r)
    (columns : ∀ x,edits (List.finRange g) (fun i=>rawAllowed ω₀ i x) (fun i=>free i x)≤r) :
    EndpointReads A E free (pathRatio U n) (128*z*V) := by
  have row0 : A.rows.Asked A.rows.first := .inl rfl
  have row2 : A.rows.Asked A.rows.third := .inr (.inr (.inl rfl))
  have exactD : pathRatio U n=G.reserve+2*a := by rw [PColorScale.reserve,prices.path,prices.slack];grind only
  have zV : 0≤z*V := Rat.mul_nonneg z0 Rat.natCast_nonneg
  have all : Gap≤128*z*V := Rat.le_trans gap (by grind only)
  have Arow := A.paid_ends_graph_center s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq
  have Acol := A.paid_ends_fixed_col s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq free
  have Agrp := A.paid_ends_group s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq
  have quote := A.endpoint_group_centers B T
  have rowFee := endpoint_row_room (n:=n) z0 rsmall gap small host
  have modes0 : ∀ i∈A.rows.first,rates i=j0Seat U n+a := fun i hi=>by
    rw [sameRate,quotaRate,A.quota_first hi];rfl
  have modes2 : ∀ i∈A.rows.third,rates i=j2Seat U n+a := fun i hi=>by
    rw [sameRate,quotaRate,A.quota_third hi];rfl
  have in0 : 0<A.rows.first.length := by
    rw [A.first]
    exact Nat.lt_of_lt_of_le (by decide : 0<10) (U.row_sizes A.big).2.1
  have in2 : 0<A.rows.third.length := by
    rw [A.third]
    have e := (U.row_sizes A.big).2.2.1
    have h := (U.row_sizes A.big).2.2.2.1
    omega
  have rateUpper (i : Fin g) : rates i≤1 := by
    rw [sameRate]
    have e := (A.rate_bounds prices a0 as i).2
    have f := G.rightKeep_pos
    grind only
  have f00 : 0≤j0Seat U n := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))
  have f20 : 0≤j2Seat U n := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _))))
  have f01 : j0Seat U n+a≤1 := (modes0 _ (List.get_mem _ ⟨0,in0⟩)) ▸ rateUpper (A.rows.first.get ⟨0,in0⟩)
  have f21 : j2Seat U n+a≤1 := (modes2 _ (List.get_mem _ ⟨0,in2⟩)) ▸ rateUpper (A.rows.third.get ⟨0,in2⟩)
  have room0 := A.endpoint_named_mass_cap B T A.rows.first row0
  have room2 := A.endpoint_named_mass_cap B T A.rows.third row2
  have within (J : List (Fin g)) (ask : A.rows.Asked J) (y : Fin N) :
      edits J (fun i=>rawAllowed ω₀ i y) (fun i=>free i y)≤r :=
    Nat.le_trans (A.endpoint_restrict_edits ask _ _) (columns y)
  refine ⟨fun x=>(A.paid_ends_anchored s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq x).grow all,
    fun x=>(A.paid_seven_host s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
      cost Q enrolled pnt col st tape Y scope E eq x).grow all,?_,A.raw_seven_size_exact E,?_,?_,?_,?_⟩
  · intro x
    rw [group_incidence E A.rows.second A.secondUnique _ (fun _=>by simp) x]
    have m := Agrp A.rows.second (.inr (.inl rfl)) x
    rw [quote.2.1] at m
    exact m.grow all
  · intro i x hr fr
    have h := Arow i x (away i x fr) (adj x) path1 exactD (Rat.le_of_lt a0)
    have r := raw_seven_ends E i (fun j=>(A.actual_seven_length_iff ⟨i,j⟩).mpr hr)
    rw [r.countP_eq]
    rw [(A.counts i).1,(A.rows.in_third hr).1,A.keep.2.1,Rat.natCast_mul,Rat.natCast_ofNat] at h
    rw [Rat.mul_comm (pathRatio U n)] at h
    exact h.grow rowFee
  · intro x y ne
    rw [A.raw_seven_city_column E x]
    have h := Acol A.rows.third row2 x [y] (by simp) (by simp)
      (by simpa only [List.mem_singleton] using ne)
      (fun z _=>within _ row2 z) f20 (Rat.le_of_lt a0) f21 modes2
    have c := endpoint_column_room (n:=n) (q:=1) z0 rsmall (by decide) gap (Rat.le_of_lt a0) small room2
    have e := h.grow c
    simpa only [List.length_singleton,Rat.pow_one,List.all_cons,List.all_nil,Bool.and_true,quote.2.2.1] using e
  · intro i x hr fr
    have h := Arow i x (away i x fr) (adj x) path1 exactD (Rat.le_of_lt a0)
    rw [(A.counts i).1,(A.rows.in_first hr).1,A.keep.2.1,Rat.natCast_mul,Rat.natCast_ofNat,
      Rat.mul_comm (pathRatio U n)] at h
    exact h.grow rowFee
  · intro x Z nd rank diff
    have e := Acol A.rows.first row0 x Z nd rank diff
      (fun z _=>within _ row0 z) f00 (Rat.le_of_lt a0) f01 modes0
    have c := endpoint_column_room (n:=n) z0 rsmall rank gap (Rat.le_of_lt a0) small room0
    simpa only [quote.1,Rat.mul_comm J0Mass] using e.grow c

end BHPT.AtomPrep.Parity.PathOpening
