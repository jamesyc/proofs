module
public import BHPT.PathProgramEndpointTransfer
public import BHPT.PathProgramEndpointCenters
public import BHPT.PathProgramSevenCensus
public import BHPT.PathProgramEndpointRecenter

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

include cost enrolled pnt col st tape Y scope eq in
theorem paid_ends_row (i : Fin g) (x : Fin N) (away : ¬rosterHome A.X.hub i x)
    {r : Nat} (debit : edits (List.finRange N) (AdjBit (rawGraph ω₀) x) (AdjBit E.residual x)≤r) :
    Near (((allRowEnds E i).countP (AdjBit E.residual x)):Rat)
      (V*(G.reserve*(((N-1:Nat):Rat)*(R₀).beta i))) ((r:Rat)+Gap) := by
  have m := A.paid_P3_row s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape i x away
  exact transported_endpoint_row E (markedHere Q.paid (D.tagged M)) i x _ m
    (A.S.marked_active_stays A.C A.high A.ok Y D Clean scope Q E eq i) debit

include cost enrolled pnt col st tape Y scope eq in
theorem paid_ends_col (J : List (Fin g)) (ask : A.rows.Asked J) (x : Fin N) (Z : List (Fin N))
    (nd : Z.Nodup) (rank : Z.length≤2) (off : x∉Z)
    {r : Nat} (debit : ∀ z∈Z,edits J (fun i=>rawAllowed ω₀ i z) (fun i=>free i z)≤r) :
    Near ((J.countP (fun i=>decide (i∈OddActual.anchored E x) && Z.all (free i))):Rat)
      (V*(J.map fun i=>(R₀).beta i*(rates i)^Z.length).sum) (((Z.length*r:Nat):Rat)+Gap) := by
  have m := A.paid_P3_column s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape J ask x Z nd rank off
  exact transported_endpoint_column E (markedHere Q.paid (D.tagged M)) J x Z _ free m
    (fun i=>A.S.marked_active_stays A.C A.high A.ok Y D Clean scope Q E eq i x) debit

include cost enrolled pnt col st tape Y scope eq in
theorem paid_ends_group (J : List (Fin g)) (ask : A.rows.Asked J) (x : Fin N) :
    Near ((J.countP (fun i=>decide (i∈OddActual.anchored E x))):Rat)
      (V*(J.map (R₀).beta).sum) Gap := by
  have m := A.paid_ends_col s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq (fun _ _=>false) J ask x []
    List.nodup_nil (by simp) (by simp) (r:=0) (by simp)
  simpa only [List.all_nil,Bool.and_true,List.length_nil,Rat.pow_zero,Rat.mul_one,Nat.zero_mul,
    Rat.natCast_ofNat,Rat.zero_add] using m

include cost enrolled pnt col st tape Y scope eq in
theorem paid_ends_anchored (x : Fin N) :
    Near ((OddActual.anchored E x).length:Rat)
      (((2*U.rows n*U.middle n+2*U.long n*U.long n+2*U.rows n*U.short n:Nat):Rat)/V) Gap := by
  have m := A.paid_ends_group s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq A.rows.rows (.inr (.inr (.inr rfl))) x
  have only : ∀ i,i∈OddActual.anchored E x→i∈A.rows.rows := by
    intro i h
    apply A.rows.active
    obtain ⟨⟨q,_⟩,_⟩ := (OddActual.anchored_mem E x i).mp h
    rw [←(A.counts i).1]
    exact Nat.zero_lt_of_lt q.isLt
  rw [anchored_count_in_roster E A.rows.rows A.rows.distinct only,(A.endpoint_group_centers B T).2.2.2] at m
  exact m

include cost enrolled pnt col st tape Y scope eq in
theorem paid_seven_row (i : Fin g) (row : i∈A.rows.third) (x : Fin N) (away : ¬rosterHome A.X.hub i x)
    {r : Nat} (debit : edits (List.finRange N) (AdjBit (rawGraph ω₀) x) (AdjBit E.residual x)≤r) :
    Near (((rawSeven E i).countP (AdjBit E.residual x)):Rat)
      (V*(G.reserve*(((N-1:Nat):Rat)*(R₀).beta i))) ((r:Rat)+Gap) := by
  have e := raw_seven_ends E i (fun q=>by rw [(A.counts i).2 q,(A.rows.in_third row).2];rfl)
  rw [e.countP_eq]
  exact A.paid_ends_row s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq i x away debit

include cost enrolled pnt col st tape Y scope eq in
theorem paid_seven_host (x : Fin N) :
    Near ((endIncidence x (allSevenPairs E)):Rat) (((2*U.rows n*U.short n:Nat):Rat)/V) Gap := by
  rw [A.seven_group_incidence E x]
  have m := A.paid_ends_group s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq A.rows.third (.inr (.inr (.inl rfl))) x
  rw [(A.endpoint_group_centers B T).2.2.1] at m
  exact m

include cost enrolled pnt col st tape Y scope eq in
theorem paid_seven_free_col (x y : Fin N) (ne : x≠y) {r : Nat}
    (debit : edits A.rows.third (fun i=>rawAllowed ω₀ i y) (fun i=>free i y)≤r) :
    Near (((List.finRange g).countP (fun i=>decide (x∈rawSeven E i) && free i y)):Rat)
      (V*(A.rows.third.map fun i=>(R₀).beta i*rates i).sum) ((r:Rat)+Gap) := by
  rw [A.raw_seven_city_column E x]
  have m := A.paid_ends_col s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq free A.rows.third (.inr (.inr (.inl rfl))) x [y]
    (by simp) (by simp) (by simpa only [List.mem_singleton] using ne)
    (fun z hz=>by have z' := List.mem_singleton.mp hz; subst z;exact debit)
  simpa only [List.all_cons,List.all_nil,Bool.and_true,List.length_singleton,Rat.pow_one,Nat.one_mul] using m


include cost enrolled pnt col st tape Y scope eq in
theorem paid_ends_fixed_col (J : List (Fin g)) (ask : A.rows.Asked J) (x : Fin N) (Z : List (Fin N))
    (nd : Z.Nodup) (rank : Z.length≤2) (off : x∉Z)
    {r : Nat} (debit : ∀ z∈Z,edits J (fun i=>rawAllowed ω₀ i z) (fun i=>free i z)≤r)
    {f a' : Rat} (f0 : 0≤f) (a'0 : 0≤a') (f1 : f+a'≤1)
    (mode : ∀ i∈J,rates i=f+a') :
    let mass := V*(J.map (R₀).beta).sum
    Near ((J.countP (fun i=>decide (i∈OddActual.anchored E x) && Z.all (free i))):Rat)
      (mass*f^Z.length) (((Z.length*r:Nat):Rat)+Gap+2*mass*a') := by
  intro mass
  have m := A.paid_ends_col s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq free J ask x Z nd rank off debit
  have sum0 : 0≤mass := by
    unfold mass
    apply Rat.mul_nonneg Rat.natCast_nonneg
    exact sum_nonneg _ _ (fun i _=>
      Rat.mul_nonneg (Rat.mul_nonneg ((R₀).low i) (Rat.le_of_lt (Rat.inv_pos.mpr
        (Rat.natCast_pos.mpr (Nat.succ_pos _))))) (Rat.le_of_lt (Rat.inv_pos.mpr
        (Rat.natCast_pos.mpr (Nat.succ_pos _)))))
  have q : V*(J.map fun i=>(R₀).beta i*(rates i)^Z.length).sum=mass*(f+a')^Z.length := by
    rw [List.map_congr_left (fun i hi=>show (R₀).beta i*(rates i)^Z.length=
      ((f+a')^Z.length)*(R₀).beta i from by rw [mode i hi,Rat.mul_comm]),rat_sum_map_scale]
    unfold mass
    grind only
  rw [q] at m
  exact m.combine (recenter_endpoint_power f0 a'0 f1 sum0 _ rank)

include cost enrolled pnt col st tape Y scope eq in
theorem paid_ends_graph_center (i : Fin g) (x : Fin N) (away : ¬rosterHome A.X.hub i x)
    {r : Nat} (debit : edits (List.finRange N) (AdjBit (rawGraph ω₀) x) (AdjBit E.residual x)≤r)
    {d : Rat} (d1 : d≤1) (reserve : d=G.reserve+2*a) (a0 : 0≤a) :
    Near (((allRowEnds E i).countP (AdjBit E.residual x)):Rat)
      (d*((2*(A.C i).count:Nat):Rat)) ((r:Rat)+Gap+3+6*a*V) := by
  have m := A.paid_ends_row s c0 stock cut fine B T prices l0 lv extra allow excluded rates C D
    cost Q enrolled pnt col st tape Y scope E eq i x away debit
  let X := (2*(A.C i).count:Nat)
  have exactMass : (R₀).mass i=(X:Rat) := rfl
  have maxNat : X≤3*N := by
    apply Rat.natCast_le_natCast.mp
    have h := (R₀).high i
    rw [exactMass] at h
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using h
  have light : G.reserve≤1 := by
    have h := Rat.mul_nonneg (by decide : (0:Rat)≤2) a0
    grind only
  have pos : 0≤G.reserve := Rat.le_of_lt G.q0
  have pp := recenter_endpoint_diagonal (Nat.succ_pos (2*n)) maxNat pos light
  have h : V*(G.reserve*(((N-1:Nat):Rat)*(R₀).beta i))=
    G.reserve*((N-1:Nat):Rat)*(X:Rat)/V := by
    have vn : 0<V := Rat.natCast_pos.mpr (Nat.succ_pos _)
    unfold MarkMeter.beta
    rw [exactMass,Rat.div_def,Rat.div_def,Rat.div_def]
    have k := Rat.mul_inv_cancel _ (Rat.ne_of_gt vn)
    grind only
  rw [h] at m
  have a1 := Rat.mul_nonneg a0 (Rat.natCast_nonneg (a:=X))
  have a2 := Rat.mul_le_mul_of_nonneg_left ((R₀).high i) (Rat.mul_nonneg (by decide : (0:Rat)≤2) a0)
  rw [exactMass] at a2
  have eqd : d*(X:Rat)=G.reserve*(X:Rat)+(2*a)*(X:Rat) := by rw [reserve,Rat.add_mul]
  have bill : (2*a)*(X:Rat)≤6*a*V := by
    have k : (2*a)*(3*V)=6*a*V := by grind only
    rwa [k] at a2
  have rate0 : 0≤6*a*V := Rat.mul_nonneg (Rat.mul_nonneg (by decide) a0) Rat.natCast_nonneg
  have p0 : 0≤(2*a)*(X:Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) a0) Rat.natCast_nonneg
  have base : Near (G.reserve*(X:Rat)) (d*(X:Rat)) (6*a*V) := by
    rw [eqd]
    exact ⟨by grind only,Rat.add_le_add_left.mpr bill⟩
  apply (m.combine (pp.combine base)).grow
  grind only

end BHPT.AtomPrep.Parity.PathOpening
