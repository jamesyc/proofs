module
public import BHPT.TerminalPhysicalHost
public import BHPT.TerminalNativePinBudget

@[expose] public section

/-! # The physical debit fits a prescribed stock margin

The same one-point tariff controls the two-position error at a fixed
structural multiple. The host correction is assessed on the original
degree and link degree ledgers, without re-sampling any anchor. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {g K v n c w : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {R : D.Expansion} {limit : Fin g→Nat} {err κ ζ : Rat}

def doubleFactor (α ρ : Rat) : Rat := 1+ρ⁻¹*ρ⁻¹*α

def linkFactor (α ρ μ : Rat) : Rat := (α^3/(ρ^36)+1)/μ

theorem doubleFactor_pos {α ρ : Rat} (α1 : 1≤α) (ρ0 : 0<ρ) :
    0<doubleFactor α ρ := by
  have h := Rat.le_of_lt (Rat.inv_pos.mpr ρ0)
  have a := Rat.mul_nonneg (Rat.mul_nonneg h h)
    (Rat.le_trans (by decide : (0:Rat)≤1) α1)
  unfold doubleFactor
  grind

private theorem height_comparison {t α : Rat} (t0 : 0≤t) (α1 : 1≤α) :
    1≤1+t*t*α ∧ t*(t*t)≤(1+t*t*α)*t ∧
    t*(t*t)*(t*α^2)≤(1+t*t*α)*(t*(t*α^1)) := by
  have α0 : 0≤α := Rat.le_trans (by decide) α1
  have a := Rat.mul_nonneg t0 t0
  have b := Rat.mul_nonneg a α0
  have d := Rat.mul_le_mul_of_nonneg_left α1 a
  have e := Rat.mul_le_mul_of_nonneg_right d t0
  rw [Rat.pow_succ, Rat.pow_one]
  grind

namespace BulkBoard
variable (B : BulkBoard R v c)

theorem publicCap_link :
    BulkDemand.publicCap K B.amp B.floor B.δ B.error B.μ≤linkFactor B.amp B.floor B.μ := by
  have lo := B.window.slack
  have u := B.window.min
  have b := B.window.static
  unfold BulkDemand.publicCap linkFactor
  rw [Rat.div_def _ B.μ,Rat.div_def _ B.μ]
  exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr u))

/-- A single-guest estimate for *both* the original degree error rate
and the extra cost of an internal physical contact. -/
theorem double_debit_of_single (err0 : 0≤err) (i : Fin g) (y z : Fin v) :
    BulkReport.error B*(v:Rat)≤B.debit (B.census i y _ B.plain_coeffs) err ∧
    B.debit (B.inner i y z) err≤doubleFactor B.amp B.floor*
      B.debit (B.census i y _ B.plain_coeffs) err := by
  let T := B.census i y _ B.plain_coeffs
  let H := B.inner i y z
  let q := doubleFactor B.amp B.floor
  obtain ⟨q1,h,t⟩ := height_comparison (Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive))
    B.window.constant
  change 1≤q at q1
  change H.height≤q*T.height at h
  change H.ticket≤q*T.ticket at t
  let m := R.exceptionCost B.label B.slots B.edges i
  have x0 : 0≤BulkReport.error B := B.window.err0
  have x := Rat.mul_nonneg x0 (Rat.natCast_nonneg (a:=v))
  constructor
  · have p := Rat.mul_nonneg T.surcharge0 (Rat.natCast_nonneg (a:=m))
    have u := T.fee_nonneg err0
    change _ ≤ BulkReport.error B*((3*v:Nat):Rat)+T.surcharge*(m:Rat)+T.fee err
    rw [Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · have b := Rat.mul_le_mul_of_nonneg_right q1 B.publicCap_nonneg
    have tic : H.surcharge≤q*T.surcharge := by
      unfold BulkReport.surcharge
      rw [Rat.mul_add]
      exact rat_add_le (by rwa [Rat.one_mul] at b) t
    have price := Rat.mul_le_mul_of_nonneg_right q1
      (Rat.mul_nonneg x0 (Rat.natCast_nonneg (a:=3*v)))
    have sur := Rat.mul_le_mul_of_nonneg_right tic (Rat.natCast_nonneg (a:=m))
    have fee := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) err0)
    change BulkReport.error B*((3*v:Nat):Rat)+H.surcharge*(m:Rat)+H.height*((v:Rat)*err) ≤
      q*(BulkReport.error B*((3*v:Nat):Rat)+T.surcharge*(m:Rat)+T.height*((v:Rat)*err))
    rw [Rat.one_mul] at price
    rw [Rat.mul_assoc] at sur fee
    rw [Rat.mul_add,Rat.mul_add]
    exact rat_add_le (rat_add_le price sur) fee

def edgePrecision (ζ α ρ : Rat) (A : Nat) : Rat :=
  ζ/(1+doubleFactor α ρ+(A:Rat))

theorem edgePrecision_pos (ζ0 : 0<ζ) (A : Nat) :
    0<edgePrecision ζ B.amp B.floor A := by
  have h := doubleFactor_pos B.window.constant B.bank.positive
  have a : 0≤(A:Rat) := Rat.natCast_nonneg
  exact Rat.mul_pos ζ0 (Rat.inv_pos.mpr (by grind))

/-- Only the finite-size accuracy is allowed to depend on atom size.
The last line concerns the absolute link charge and has no K. -/
structure EdgePrecision (w v K A J : Nat) (α ρ μ ζ δ e ε err : Rat) : Prop where
  positive : 0<ζ
  sign : 0≤err
  tariff : slotStructuralTariff α ρ μ (edgePrecision ζ α ρ A/2)≤w
  total : δ≤slotTolerance K α ρ μ (edgePrecision ζ α ρ A/2)
  localError : e≤slotTolerance K α ρ μ (edgePrecision ζ α ρ A/2)
  fence : ε≤slotTolerance K α ρ μ (edgePrecision ζ α ρ A/2)
  fixed : err≤slotBankCap (edgePrecision ζ α ρ A) ρ
  links : linkFactor α ρ μ*(J:Rat)≤ζ/8*(v:Rat)

private theorem scaled_edge_cost {q ζ V : Rat} {A : Nat} (q0 : 0<q)
    (p : 0<ζ) (V0 : 0≤V) :
    let k := ζ/(1+q+(A:Rat))
    2*V*(q*(k/20*V)+q*(k/20*V))+
      V*((k/20*V*(A:Rat)+ζ/8*V)+(k/20*V*(A:Rat)+ζ/8*V))≤V^2*(ζ/2) := by
  intro k
  have a0 : 0≤(A:Rat) := Rat.natCast_nonneg
  have r : 0<1+q+(A:Rat) := by grind
  have eq : k*(1+q+(A:Rat))=ζ := Rat.div_mul_cancel (Rat.ne_of_gt r)
  have k0 : 0≤k := Rat.le_of_lt (Rat.mul_pos p (Rat.inv_pos.mpr r))
  have ka := Rat.mul_nonneg k0 a0
  have kq := Rat.mul_nonneg k0 (Rat.le_of_lt q0)
  have step : 2*(q*(k/20)+q*(k/20))+
      ((k/20*(A:Rat)+ζ/8)+(k/20*(A:Rat)+ζ/8))≤ζ/2 := by grind
  have bound := Rat.mul_le_mul_of_nonneg_left step (Rat.mul_nonneg V0 V0)
  rw [Rat.pow_succ,Rat.pow_one]
  grind

theorem physical_debit_from_ledgers (cost : D.Costed w v limit) (guests : g≤2*v)
    {A J : Nat} (param : EdgePrecision w v K A J B.amp B.floor B.μ ζ B.δ B.error B.ε err)
    (deg : ∀ z,B.hostLedger z (fun i => (F i).graph.degree)≤A*v)
    (links : ∀ z,B.hostLedger z (fun i => (D i).linkDegree)≤J) (f : Edge v) :
    B.physicalDebit err f ≤ (v:Rat)^2*(ζ/2) := by
  let k := edgePrecision ζ B.amp B.floor A
  let q := doubleFactor B.amp B.floor
  have q0 : 0<q := doubleFactor_pos B.window.constant B.bank.positive
  have k0 : 0<k := B.edgePrecision_pos param.positive A
  have single := B.census_debit_independent_bank cost k0 param.tariff param.total
    param.localError param.fence param.fixed
  have twin (i : Fin g) (y z : Fin v) :
      B.debit (B.inner i y z) err ≤ q*(k/20*(v:Rat)) :=
    Rat.le_trans (B.double_debit_of_single param.sign i y z).2
      (Rat.mul_le_mul_of_nonneg_left (single i y) (Rat.le_of_lt q0))
  have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
  have base0 : 0≤k/20*(v:Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt k0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide)))) v0
  have rate (z : Fin v) : BulkReport.error B*(B.hostLedger z (fun i => (F i).graph.degree):Rat)
      ≤k/20*(v:Rat)*(A:Rat) := by
    by_cases h : 0<g
    · have q := Rat.le_trans (B.double_debit_of_single param.sign ⟨0,h⟩ z z).1
        (single ⟨0,h⟩ z)
      apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (deg z)) B.window.err0)
      rw [Rat.natCast_mul,Rat.mul_comm (A:Rat),←Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_right q Rat.natCast_nonneg
    · have hg : g=0 := by omega
      have zero : B.hostLedger z (fun i => (F i).graph.degree)=0 := by
        have h : List.finRange g=[] := by rw [hg];rfl
        rw [hostLedger,h,List.map_nil,List.sum_nil]
      rw [zero,show ((0:Nat):Rat)=0 from rfl,Rat.mul_zero]
      exact Rat.mul_nonneg base0 Rat.natCast_nonneg
  have door (z : Fin v) : B.hostDebt z ≤ k/20*(v:Rat)*(A:Rat)+ζ/8*(v:Rat) := by
    apply rat_add_le (rate z)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (links z)) B.publicCap_nonneg)
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right B.publicCap_link Rat.natCast_nonneg) param.links)
  have occ := rat_sum_map_le (List.finRange g) _ _
    (fun i _ => rat_add_le (twin i f.low f.high) (twin i f.high f.low))
  rw [rat_sum_const,List.length_finRange] at occ
  have gc := Rat.natCast_le_natCast.mpr guests
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at gc
  have qx := Rat.mul_nonneg (Rat.le_of_lt q0) base0
  have inside := Rat.le_trans occ (Rat.mul_le_mul_of_nonneg_right gc (Rat.add_nonneg qx qx))
  exact Rat.le_trans (rat_add_le inside (Rat.mul_le_mul_of_nonneg_left
    (rat_add_le (door f.high) (door f.low)) v0)) (scaled_edge_cost q0 param.positive v0)

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {X P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p X W) {hist : Trace v} (reach : run.Reaches P hist)
    (bal : X.cur.todoBalance W) {C a : Nat} (terms : DegreeTerms D v C p)

include reach in
/-- Both orientations, both endpoints, all guests, one reached trace. -/
theorem physical_debit_measured (cost : D.Costed w v limit) (guests : g≤2*v)
    (label : B.label=P.cur.label) {hub : List (HubPlacement v g)} {r pair cap b : Nat}
    (ready : P.ShortReady hub r pair cap b)
    (old : ∀ z,X.cur.measuredWeight (nonhubDegrees D) [z]≤a*v)
    (pass : ∀ t∈run.nonhubMenu bal terms,t.fail P hist=false)
    (param : EdgePrecision w v K (a+loadMultiple C) (cap+b)
      B.amp B.floor B.μ ζ B.δ B.error B.ε err) (f : Edge v) :
    B.physicalDebit err f≤(v:Rat)^2*(ζ/2) := by
  apply B.physical_debit_from_ledgers cost guests param
  · intro z
    rw [Nat.add_mul]
    exact Nat.le_trans (Nat.le_of_lt (run.nonhub_menu_pass bal terms B reach label pass z))
      (Nat.add_le_add_right (old z) _)
  · intro z
    rw [←ready.2.2.2.2.2.2]
    exact ledger_links_paid B P (reach.length_done run).2 label ready.1 z

/-- The common selector's native slot and two-point alarms reserve
one eighth. The additional degree alarm costs below one sixteenth. -/
theorem degree_alarm_room (other : List run.Alarm)
    (fee : (other.map Alarm.cost).sum<13/16) :
    ((run.nonhubMenu bal terms ++ other).map Alarm.cost).sum<7/8 := by
  rw [List.map_append,List.sum_append]
  have h := run.nonhub_menu_fee bal terms
  grind

end BulkBoard
end BHPT.AtomPrep.PinMerge
