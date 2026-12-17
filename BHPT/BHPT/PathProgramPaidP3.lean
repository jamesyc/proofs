module
public import BHPT.PathProgramPaidMeter
public import BHPT.PathProgramTraced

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

include A prices in
theorem broad_pos : 0<G.broad := by
  rw [prices.broad,pathBroad]
  exact Rat.mul_pos (Rat.natCast_pos.mpr (show 0<U.broad n by
    have h := U.slots A.big;omega)) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.succ_pos _)))

theorem seen_marked_row (i : Fin g) (x : Fin N) (away : ¬rosterHome A.X.hub i x) :
    Box (((List.finRange N).map fun y=>indicator (AdjBit (rawGraph ω₀) x y)*
        slotFactor Pnt U₀ C.m.σ ink i y*(R₀).beta i).sum -
      G.reserve*(((N-1:Nat):Rat)*(R₀).beta i)) (3*δ+A.Z.loss*(6/ρ)) := by
  have m := List.mem_append_left ((R₀).columns A.rows.first A.firstUnique ++
    ((R₀).columns A.rows.second A.secondUnique ++ ((R₀).columns A.rows.third A.thirdUnique ++
        (R₀).columns A.rows.rows A.rows.distinct))) ((R₀).row_in i x)
  exact (R₀).post_row C.m.d C.outer.tape C.m.σ i x C.outer.selected C.m.ω
    (rosterHome A.X.hub) B.named away (A.broad_pos prices) A.Z.loss_pos (C.mixed _ m)

theorem seen_marked_column (I : List (Fin g)) (asked : A.rows.Asked I)
    (y : Fin N) (Z : List (Fin N)) (nd : Z.Nodup) (rank : Z.length≤2) (free : y∉Z) :
    Box ((I.map fun i=>indicator (Z.all (rawAllowed ω₀ i))*
        slotFactor Pnt U₀ C.m.σ ink i y*(R₀).beta i).sum -
      (I.map fun i=>(R₀).beta i*(rates i)^Z.length).sum) (3*δ+A.Z.loss*(6/ρ)) := by
  have incl : (R₀).column I (Groups.asked_unique asked) y Z∈A.markMenu B T := by
    have m := (R₀).column_in I (Groups.asked_unique asked) y Z nd rank
    refine List.mem_append_right _ ?_
    rcases asked with rfl|rfl|rfl|rfl
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (List.mem_append_left _ m)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m))
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m))
  exact (R₀).post_column C.m.d C.outer.tape C.m.σ I _ y Z nd free C.outer.selected C.m.ω
    (A.broad_pos prices) s.upper A.Z.loss_pos (C.mixed _ incl)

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

include cost enrolled pnt col st tape in
theorem paid_P3_row (i : Fin g) (x : Fin N) (away : ¬rosterHome A.X.hub i x) :
    Box ((rowMarkedCount Q.paid (D.tagged M) (rawGraph ω₀) i x:Rat)-
      V*(G.reserve*(((N-1:Nat):Rat)*(R₀).beta i))) Gap := by
  refine D.measured_mark_row M cost Q enrolled i x _ ?_
  have j := A.S.canonical_nominal A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D i
  simp only [BulkBoard.spurSlotPrice, pnt,col,st,tape,j]
  exact A.seen_marked_row s c0 stock cut fine B T prices l0 lv extra allow excluded rates C i x away

include cost enrolled pnt col st tape in
theorem paid_P3_column (I : List (Fin g)) (asked : A.rows.Asked I)
    (y : Fin N) (Z : List (Fin N)) (nd : Z.Nodup) (rank : Z.length≤2) (free : y∉Z) :
    Box ((colMarkedCount Q.paid (D.tagged M) ω₀ I y Z:Rat)-
      V*(I.map fun i=>(R₀).beta i*(rates i)^Z.length).sum) Gap := by
  refine D.measured_mark_column M cost Q enrolled I asked y Z nd rank _ ?_
  have j := A.S.canonical_nominal A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) D
  simp only [BulkBoard.spurSlotPrice,pnt,col,st,tape,j]
  exact A.seen_marked_column s c0 stock cut fine B T prices l0 lv extra allow excluded rates C
    I asked y Z nd rank free
end BHPT.AtomPrep.Parity.PathOpening
