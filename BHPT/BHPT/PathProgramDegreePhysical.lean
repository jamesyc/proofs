module
public import BHPT.PathProgramDegreeGeometry
public import BHPT.PathCaseADegreePerm
public import BHPT.PathProgramTraced
public import BHPT.PathCaseAScopedExterior
public import BHPT.TerminalPinDegree

@[expose] public section

/-! The paid physical edge list after scoped activation is the same
list up to permutation. Normalize the P1 volume, literal prior pin
invoice, and original registered raw degree in a single comparison. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin PTilt
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n)
    (fine : pathTiltSeed c≤h) (l0 : 1≤l)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (lv : 16≤Nat.log2 (hostOrder n))
    (extra : List (BulkColumn (hostOrder n) g 5))
    (allow : Fin g→Fin (hostOrder n)→Bool) (excluded : Fin (hostOrder n)→Fin (hostOrder n)→Bool)
    (rates : Fin g→Rat)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "In" => (A.input c0 cut s stock)
local notation "Seat" => (A.working c0 cut s stock fine)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "Clean" => (A.S.expand_clean A.C A.high A.ok)
local notation "Λ" => (primaryMax c+primaryMin c/2)

variable (C : A.Traced s c0 stock cut fine B T prices l0 lv extra allow excluded rates δ)
    (I : A.S.D.Installed (hostOrder n))
    (O : ActualHubAllocation A.X.hub (A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius))
    (H : BulkBoard A.R (hostOrder n) 5)
    {tests : List (BulkWatch H.job)} {η : Rat}
local notation "M" => (A.S.pathChanges A.C A.high A.ok Clean H)
variable (Q : H.Built (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) H)
    C.m.k (H.withDegrees tests) η)
    (scope : ScopedActivation
      (H.policyAt (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) H) false)
      (H.policyAt (A.S.pathChanges A.C A.high A.ok (A.S.expand_clean A.C A.high A.ok) H) true)
      H.status H.tape (A.R.table I.label I.slotOK I.edgeOK))
local notation "Paid" => (A.R.pay (scope.paid Q.paid Q.purchased))

set_option maxHeartbeats 3500000 in
theorem path_pin_degree_paid (hold : A.X.extendsOld O I.label)
    (pin : ∀ y,(A.offer c0 B T).incomingTarget ε y≤O.incomingDegree y)
    (y : Fin N) :
    idealPinDegree A.X.hub A.J.pin.O y-3*ε*(N:Rat)≤
      (edgeIncidence y (I.receipts.map AtomPriorReceipt.paid):Rat) := by
  have low := Rat.le_trans ((A.offer c0 B T).incoming_target_price ε y)
    (Rat.natCast_le_natCast.mpr (pin y))
  have eq : (A.offer c0 B T).profile=A.J.pin.O := rfl
  unfold BulkHubOffer.incomingIdeal at low
  rw [eq] at low
  have havePins := A.X.original_pin_receipts O I (fun _=>rfl) hold
  have exactCount := O.physical_incidence y
  have same : (fun e=>backupTouches e y)=(Graph.incident y) := by
    funext e
    simp [backupTouches,Graph.incident,eq_comm]
  rw [same] at exactCount
  have sub : O.physicalEdges⊆I.receipts.map AtomPriorReceipt.paid := by
    intro f m
    obtain ⟨p,h,rfl⟩ := havePins f m
    exact List.mem_map.mpr ⟨p,h,rfl⟩
  have count : edgeIncidence y O.physicalEdges≤edgeIncidence y (I.receipts.map AtomPriorReceipt.paid) :=
    List.Nodup.length_le_of_subset ((O.physical_distinct A.X.hub_key_nd).filter _) (fun e m=>List.mem_filter.mpr ⟨sub (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩)
  change edgeIncidence y O.physicalEdges = _ at exactCount
  rw [exactCount] at count
  have total := Rat.natCast_le_natCast.mpr count
  rw [Rat.natCast_add] at total
  unfold idealPinDegree
  grind only

set_option maxHeartbeats 4900000 in
theorem master_residual_degree
    (hold : A.X.extendsOld O I.label)
    (pin : ∀ y,(A.offer c0 B T).incomingTarget ε y≤O.incomingDegree y)
    (w0 : 0<w) (a0 : 0<a) (lbig : natCeil (256*Λ/a)≤l)
    (large : Program.p1GeometryCutoff w K (2*prepCoeff w K) 10 (primaryMin c) (primaryMax c) a≤N)
    (law : ∀ j,(H.cell j).source=(Seat).law j)
    (y : Fin N) (penalty : Rat)
    (color : (H.pathOrdinaryNominal M y+H.sourcePlan (fun _=>1) y)/(N:Rat)-penalty≤
      (H.contacts y:Rat)+H.pathDegreePrice M y)
    (room : 16≤a*(N:Rat)) (smallRaw : δ≤a/8) (smallPin : 3*ε*(N:Rat)≤a*(N:Rat)/8)
    (smallColor : a*(N:Rat)/16+penalty≤a*(N:Rat)/8) (smallPaid : η*(N:Rat)≤a*(N:Rat)/8)
    (cap : Nat) (capOk : 3*a*(N:Rat)≤(cap:Rat))
    (p0 : 0≤G.reserve ∧ G.reserve≤1) (s0 : ∀ i,0≤rates i ∧ rates i≤1) :
    ((Crop).residual I Paid).degree y≤(rawGraph (RawThin.raw C.outer.tape)).degree y+cap := by
  have qraw : RawQuery.neighbors (RawStar.degree y) ∈
      fullRawMenu A.rows.first A.rows.second A.rows.third A.firstUnique A.secondUnique A.thirdUnique
        A.rows.rows A.rows.distinct := by
    unfold fullRawMenu
    exact List.mem_append_left _ (List.mem_append_left _
      (path_raw_degree_mem A.rows.rows A.rows.third A.rows.distinct A.thirdUnique y))
  have fixed : (In).pathMass=G.path := by
    rw [prices.path]
    change Volume.fraction (n:=n) (debit A.C)=pathRatio U n
    rw [A.edges]
    rfl
  have rawRate : G.reserve=(In).pathMass-2*a := by
    rw [fixed,←prices.slack]
    rfl
  have p : ((A.R.pay Q.paid).choices.flatMap AtomChoice.edges).Perm
      ((Paid).choices.flatMap AtomChoice.edges) := by
    unfold AtomDecomposition.Expansion.pay
    exact (A.R.rows_edges Q.paid.choices).trans
      (by rw [←scope.paid_edges Q.paid Q.purchased]
          exact (A.R.rows_edges (scope.paid Q.paid Q.purchased).choices).symm)
  exact (Crop).p1_same_tape_degree_perm I Paid (Nat.succ_pos _) A.J In (A.actual_spine c0 cut s stock)
    (A.normalized_stock s c0 stock cut) rfl s.positive (Rat.le_of_lt (primary_floor_ranges c0).2.2.2.2.1) a
    (Rat.le_of_lt a0) C.outer rawRate p0 s0 H M Q y qraw p (3*ε*(N:Rat)) (a*(N:Rat)/16) penalty cap
    (A.path_pin_degree_paid c0 B T I O hold pin y) (A.path_order_price s c0 stock cut fine l0 w0 a0 lbig large H I law y)
    color room smallRaw smallPin smallColor smallPaid capOk
end BHPT.AtomPrep.Parity.PathOpening
