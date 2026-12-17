module
public import BHPT.TerminalNativePinBudget
public import BHPT.TerminalNativeTipBook
public import BHPT.TerminalNativeDegreeBank

@[expose] public section

/-! # Fixed bank inflation before the atom-size choice.

Inflation is not the vanishing dyadic sampler error. Pick the former
using only the constants of the ideal law and colour scales, and
then run the latter with the precision from TerminalNativePinBudget.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor

def fixedPinFloor (κ δ ε : Rat) : Rat :=
  min (ε*δ) (min (κ/20) (SColorScale.sigma κ δ ε))

def fixedPinBill (κ δ ε : Rat) : Rat :=
  slotBankCap κ (fixedPinFloor κ δ ε)/48

def fixedPinMultiplier (α κ δ ε F extra : Rat) : Rat :=
  let σ := SColorScale.sigma κ δ ε
  let term := α^3*(fixedPinFloor κ δ ε)⁻¹*F
  min 1 (min (extra/(1+σ)) (fixedPinBill κ δ ε/(4*(1+σ*term))))

/-- The future bank inflation, calculated without host labels, atom size,
host order, or an already-built scaffold. -/
def fixedPinInflation (α κ δ ε F extra : Rat) : Rat :=
  SColorScale.sigma κ δ ε*fixedPinMultiplier α κ δ ε F extra

/-- The physical bank's global scale is determined by the same fixed numbers. -/
def fixedPinBeta (α κ δ ε F extra lam0 : Rat) : Rat :=
  inflation (1-SColorScale.chi κ δ lam0) (fixedPinInflation α κ δ ε F extra)*F

private theorem min_pos {x y : Rat} (x0 : 0<x) (y0 : 0<y) :
    0<min x y := by rw [Rat.min_def]; split <;> assumption

private theorem min_le (x y : Rat) : min x y≤x ∧ min x y≤y := by
  rw [Rat.min_def]; split <;> grind

theorem fixedPinFloor_pos {κ δ ε : Rat} (k0 : 0<κ) (d0 : 0<δ) (e0 : 0<ε) :
    0<fixedPinFloor κ δ ε := by
  have es := Rat.mul_pos e0 d0
  have kp : 0<κ/20 := Rat.mul_pos k0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have sp : 0<SColorScale.sigma κ δ ε := Rat.mul_pos (min_pos es k0)
    (Rat.inv_pos.mpr (by decide : (0:Rat)<100))
  exact min_pos es (min_pos kp sp)

theorem fixedPinBill_pos {κ δ ε : Rat} (k0 : 0<κ) (d0 : 0<δ) (e0 : 0<ε) :
    0<fixedPinBill κ δ ε :=
  Rat.mul_pos (Rat.mul_pos (Rat.mul_pos k0 (fixedPinFloor_pos k0 d0 e0))
    (Rat.inv_pos.mpr (by decide : (0:Rat)<40)))
    (Rat.inv_pos.mpr (by decide : (0:Rat)<48))

/-- A positive fixed inflation satisfies the signed pin share and
any stricter positive ceiling imposed by the other branches. -/
theorem fixedPinMultiplier_spec {α κ δ ε F extra : Rat}
    (a0 : 0≤α) (k0 : 0<κ) (d0 : 0<δ) (e0 : 0<ε) (f0 : 0≤F) (x0 : 0<extra) :
    let z := fixedPinMultiplier α κ δ ε F extra
    let ζ := SColorScale.sigma κ δ ε*z
    let b := fixedPinBill κ δ ε
    0<z ∧ z≤1 ∧ 0<ζ ∧ ζ≤extra ∧ ζ*(α^3*(fixedPinFloor κ δ ε)⁻¹*F)≤b/4 := by
  intro z ζ b
  let σ := SColorScale.sigma κ δ ε
  let term := α^3*(fixedPinFloor κ δ ε)⁻¹*F
  have σ0 : 0<σ := Rat.mul_pos (min_pos (Rat.mul_pos e0 d0) k0)
    (Rat.inv_pos.mpr (by decide : (0:Rat)<100))
  have term0 : 0≤term := Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg a0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (fixedPinFloor_pos k0 d0 e0)))) f0
  have s0 : 0<1+σ := by grind
  have D0 : 0<4*(1+σ*term) := Rat.mul_pos (by decide)
    (by have := Rat.mul_nonneg (Rat.le_of_lt σ0) term0; grind)
  have b0 := fixedPinBill_pos k0 d0 e0
  have z0 : 0<z := min_pos (by decide) (min_pos (Rat.mul_pos x0 (Rat.inv_pos.mpr s0))
    (Rat.mul_pos b0 (Rat.inv_pos.mpr D0)))
  have m := min_le (1:Rat) (min (extra/(1+σ)) (b/(4*(1+σ*term))))
  have n := min_le (extra/(1+σ)) (b/(4*(1+σ*term)))
  have L := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans m.2 n.1) (Rat.le_of_lt s0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt s0)] at L
  have H := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans m.2 n.2) (Rat.le_of_lt D0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt D0)] at H
  have e : ζ≤extra := by
    change z*(1+σ)≤extra at L
    change σ*z≤extra
    grind
  refine ⟨z0,m.1,Rat.mul_pos σ0 z0,e,?_⟩
  change z*(4*(1+σ*term))≤b at H
  change (σ*z)*term≤b/4
  have four : (4:Rat)*(4:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by decide)
  have hf := Rat.mul_le_mul_of_nonneg_right H (by decide +kernel : 0≤(4:Rat)⁻¹)
  simp only [Rat.div_def]
  grind

theorem pinBankQuarter (κ δ ε e : Rat)
    (p : e≤slotBankCap κ (fixedPinFloor κ δ ε)/8) :
    e+6*fixedPinBill κ δ ε≤slotBankCap κ (fixedPinFloor κ δ ε)/4 := by
  unfold fixedPinBill
  grind

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open PinMerge TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} (J : TipBook R X n)

/-- Original tape with its source equalities and the fixed prior
inflation budget. The multiplier uses only the scalar laws (J.κ and
J.b from the original roster) and ε, never the atom size K. -/
theorem native_tape_for_signed_pins (fit : Fits n F) (lam0 ε extra : Rat)
    (lam0p : 0<lam0) (low : lam0≤J.leafFraction)
    (ε0 : 0<ε) (εcap : ε≤lam0/10)
    (extra0 : 0<extra) (extra1 : extra≤1)
    (big : natCeil (4/J.κ)≤v) :
    let α := EdgeLaw.Envelope.amp J.κ J.M
    let κ := J.κ/2
    let δ := J.b/32
    let bill := fixedPinBill κ δ ε
    ∃ C : SColorScale, ∃ B : X.SourceDegreeBank J.book C, ∃ T : Tape J B.bank C,
      C.leaf=J.leafFraction ∧ C.ε=ε ∧ T.old=X.skeletonEdges ∧ T.sk=X.occupied ∧
      T.radius=X.bound.radius ∧ C.κ=κ ∧ C.jointFloor=fixedPinFloor κ δ ε ∧
      C.ζ=fixedPinInflation α κ δ ε J.M extra ∧
      C.ρ=SColorScale.chi κ δ lam0 ∧ B.bank.scale*J.M=fixedPinBeta α κ δ ε J.M extra lam0 ∧
      0<C.ζ ∧ C.ζ≤extra ∧ C.ζ≤1 ∧
      C.ζ*(α^3*C.jointFloor⁻¹*J.M)≤bill/4 ∧
      1≤α ∧ (v:Rat)*J.seat.p=α ∧ 0<bill ∧ bill≤1 := by
  intro α κ δ bill
  have κ0 : 0<κ := Rat.mul_pos J.k0 (Rat.inv_pos.mpr (by decide))
  have δ0 : 0<δ := Rat.mul_pos J.b0 (Rat.inv_pos.mpr (by decide))
  have m0 : 0≤J.M := Rat.le_trans (by decide) J.m1
  have k1 : J.κ≤1 := Rat.le_trans J.margin J.b1
  have α1 : 1≤α := by
    apply Rat.le_of_mul_le_mul_right _ J.k0
    change 1*J.κ≤(2*J.M/J.κ)*J.κ
    rw [Rat.div_mul_cancel (Rat.ne_of_gt J.k0),Rat.one_mul]
    have m := Rat.mul_le_mul_of_nonneg_left J.m1 (by decide : (0:Rat)≤2)
    grind
  have u := fixedPinMultiplier_spec (Rat.le_trans (by decide) α1) κ0 δ0 ε0 m0 extra0
  let z := fixedPinMultiplier α κ δ ε J.M extra
  obtain ⟨C,B,T,leaf,eps,old,skel,radius,hκ,hδ,hσ,hρ,hζ⟩ :=
    J.native_tape_chosen fit lam0 ε z lam0p low ε0 εcap (Rat.le_of_lt u.1) u.2.1 big
  have hf : C.jointFloor=fixedPinFloor κ δ ε := by
    unfold SColorScale.jointFloor fixedPinFloor
    rw [hκ,hδ,hσ,eps]
  have he : C.ζ=SColorScale.sigma κ δ ε*z := by rw [hζ,hσ]
  have bill0 := fixedPinBill_pos κ0 δ0 ε0
  have bf : C.jointFloor≤1 := by
    have p := Rat.le_trans C.joint_floor.2.2.1
      (Rat.mul_le_mul_of_nonneg_right (show C.κ≤1 from by rw [hκ]; grind)
        (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<20))))
    exact Rat.le_trans p (by decide +kernel)
  have bill1 : bill≤1 := by
    have κ1 : κ≤1 := by dsimp [κ]; grind
    have p := Rat.mul_le_mul_of_nonneg_right κ1 (Rat.le_of_lt C.joint_floor.1)
    rw [Rat.one_mul,hf] at p
    have h := Rat.le_trans p (hf ▸ bf)
    have k := Rat.mul_le_mul_of_nonneg_right h
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<40)))
    have t := Rat.mul_le_mul_of_nonneg_right k
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<48)))
    exact Rat.le_trans t (by decide +kernel)
  have β : B.bank.scale*J.M=fixedPinBeta α κ δ ε J.M extra lam0 := by
    rw [B.scale,hρ,he]; rfl
  refine ⟨C,B,T,leaf,eps,old,skel,radius,hκ,hf,he,hρ,β,?_⟩
  refine ⟨he ▸ u.2.2.1,he ▸ u.2.2.2.1,Rat.le_trans (he ▸ u.2.2.2.1) extra1,?_,
    α1,EdgeLaw.Envelope.exact_amp J.v0,bill0,bill1⟩
  rw [he,hf]
  exact u.2.2.2.2

end BHPT.AtomPrep.AtomDecomposition.TipBook

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Decomp

/-- Exact cutoff computed before the scaffold and tape are built.
Only this dyadic cutoff, not its fixed tolerances, takes K. -/
def preScaffoldPinMergeCutoff (w K : Nat) (α κ δ ε F extra lam0 μ : Rat) : Nat :=
  let ζ := fixedPinInflation α κ δ ε F extra
  let β := fixedPinBeta α κ δ ε F extra lam0
  terminalMergeCutoff w K
    (pinTollMergePrecision K α (fixedPinFloor κ δ ε) μ κ β ζ (fixedPinBill κ δ ε))

/-- The next stages share the single merge witness returned here.
Its depth/reach set the old scaffold geometry, its error sets the
native colour tolerances, and its denominator pays the pin toll. -/
theorem pre_scaffold_pin_merge (w K v : Nat) {α κ δ ε F extra lam0 μ : Rat}
    (a0 : 0≤α) (k0 : 0<κ) (k1 : κ≤1) (d0 : 0<δ) (e0 : 0<ε) (f0 : 0≤F)
    (extra0 : 0<extra) (m0 : 0<μ)
    (large : preScaffoldPinMergeCutoff w K α κ δ ε F extra lam0 μ≤v) :
    let ρ := fixedPinFloor κ δ ε
    let ζ := fixedPinInflation α κ δ ε F extra
    let β := fixedPinBeta α κ δ ε F extra lam0
    let bill := fixedPinBill κ δ ε
    ∃ Z : PocketMerge,
      let Q := 2*Decomp.hubQuota w K v
      let R := terminalMergeMultiplier w K*(mergeLogDepth v)^5
      let q := pinTollMergePrecision K α ρ μ κ β ζ bill /8
      0<q ∧ q≤ζ/8 ∧ Z.loss≤ζ/8 ∧
      Z.steps≤R ∧ Z.reach+1≤R ∧ Q+1≤2^R ∧ (Q:Rat)≤ζ/4*((2^Z.steps:Nat):Rat) ∧
      q≤slotTolerance K α ρ μ (κ/2) ∧ Z.loss≤slotTolerance K α ρ μ (κ/2) ∧
      q≤PinToll.precision α ρ β bill ∧ Z.loss≤PinToll.precision α ρ β bill ∧
      (Q:Rat)/((2^Z.steps:Nat):Rat)≤PinToll.precision α ρ β bill := by
  intro ρ ζ β bill
  have z0 : 0<ζ := (fixedPinMultiplier_spec a0 k0 d0 e0 f0 extra0).2.2.1
  let s := 1-SColorScale.chi κ δ lam0
  have hc : SColorScale.chi κ δ lam0 ≤ κ/100 :=
    Rat.mul_le_mul_of_nonneg_right (min_le κ (lam0*δ)).1
      (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<100)))
  have hc' := Rat.mul_le_mul_of_nonneg_right k1
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<100)))
  have hs : 0<s := by
    have u : (100:Rat)⁻¹<1 := by decide +kernel
    simp only [Rat.div_def,Rat.one_mul] at hc hc'
    dsimp [s]
    grind
  have b0 : 0≤β := by
    change 0≤((1+ζ)/(s*s))*F
    have h := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hs hs))
    exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) h) f0
  exact actual_pin_toll_merge w K v a0 (fixedPinFloor_pos k0 d0 e0) m0 k0 b0 z0
    (fixedPinBill_pos k0 d0 e0) large

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open PinMerge PinColor Coins
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} (J : TipBook R X n)
    {C : SColorScale} (B : X.SourceDegreeBank J.book C) (T : Tape J B.bank C)

namespace Tape

/-- The exact bank offer used by the actual later sampler. -/
noncomputable def signedPinOffer (Z : PocketMerge) (protect : C.ρ<1)
    (active : ∀ h∈X.hub,0<h.pins) :
    BulkHubOffer (T.colors.bulkPaint Z.steps B.scale protect) X.hub :=
  B.offer T.colors Z.steps protect J.v0 (Rat.le_trans (by decide) J.m1) active

theorem signed_pin_offer_mask (Z : PocketMerge) (protect : C.ρ<1)
    (active : ∀ h∈X.hub,0<h.pins)
    (old : T.old=X.skeletonEdges) (sk : T.sk=X.occupied) (r : T.radius=X.bound.radius) :
    (signedPinOffer J B T Z protect active).mask=
      actualPinMask X.hub T.old T.sk J.book.pin.exceptional T.radius := by
  rw [old,sk,r]
  rfl

/-- All the actual source sizes consumed by settled_pin_score_paid
derive from the original scaffold, not from a separate cap on the
sampled pin receipts. -/
theorem signed_pin_source_envelopes (Z : PocketMerge) (protect : C.ρ<1)
    (active : ∀ h∈X.hub,0<h.pins)
    (M : BulkSelection (signedPinOffer J B T Z protect active))
    (old : M.old=X.skeletonEdges) (sk : M.sk=X.occupied) (ex : M.Z=J.book.pin.exceptional)
    (radius : M.radius=X.bound.radius) (E : Nat) (j : Nat) (E0 : 0<E)
    (bounds : let z := E*(v.log2.log2+1)^j
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧
      X.bound.cap+1≤2^z ∧ X.bound.radius≤z)
    (a : J.a≤admissionLimit X.bound.fixedDegree) :
    let d := X.bound.fixedDegree
    let s := d+X.bound.perGuest
    let b := (X.columnCap+1)*s
    (∀ x,(rosterIncidence X.hub x).length≤d) ∧
    (∀ x,(X.scaffoldPalette.forbidden x).length≤b) ∧
    (∀ h∈X.hub,(oldNeighbors M.old h.site).length≤b) ∧
    (∀ i,(M.sk i).length≤s) ∧
    M.guardCap d b s+3*((d+1)^X.bound.radius+(b+2*(d+1)^X.bound.radius))+J.a ≤
      2^((11*E^2)*(v.log2.log2+1)^(2*j)) := by
  intro d s b
  obtain ⟨D,P,L,O⟩ := bounds
  let z := E*(v.log2.log2+1)^j
  have z0 : 0<z := Nat.mul_pos E0 (Nat.pow_pos (by omega))
  have A : M.Z.length≤J.a := by rw [ex]; exact J.book.pin.exceptional_bound
  have H := X.pin_toll_source_exponent M J.a X.bound.radius z z0 D P L
    (show M.radius≤z by rw [radius]; exact O) O a A
  have eq : 11*z^2=(11*E^2)*(v.log2.log2+1)^(2*j) := by
    unfold z
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 2,Nat.mul_assoc]
  rw [eq] at H
  exact ⟨X.bound.fixedRoom,X.scaffold_palette_row,
    (fun h _=>by rw [old]; exact X.old_neighbor_width h.site),
    (fun i=>by rw [sk,Scaffold.occupied,List.length_map]; exact X.skeleton_rows_from_schedule i), H⟩

end Tape
end BHPT.AtomPrep.AtomDecomposition.TipBook

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {g v K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} (J : TipBook R X n)
    {C : SColorScale} (B : X.SourceDegreeBank J.book C) (T : Tape J B.bank C)
    (Z : PocketMerge) (protect : C.ρ<1) (activ : ∀ h∈X.hub,0<h.pins)
    (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)

local notation "offer" => signedPinOffer J B T Z protect activ
local notation "rad₀" => X.bound.radius
local notation "degree₀" => X.bound.fixedDegree
local notation "guest₀" => (X.bound.fixedDegree+X.bound.perGuest)
local notation "width₀" => ((X.columnCap+1)*guest₀)
local notation "floor₀" => C.jointFloor
local notation "bill₀" => (slotBankCap C.κ floor₀/48)
local notation "room₀" => X.bound.fixedRoom
local notation "thin₀" => X.scaffold_palette_row

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)

theorem signed_pin_book_mask : (offer).mask=X.actualPinPool J.book.pin.exceptional rad₀ := rfl

local notation "bookMask" => signed_pin_book_mask J B T Z protect activ

set_option maxHeartbeats 650000 in
/-- The native source-constructed offer, taped forecast and literal
ordered pin cards settle one quarter of the fixed bank budget for all
live slot reports. The displayed numerical accuracy floors are exactly
those of pre_scaffold_pin_merge. No ad hoc forecast or source bill
remains in the interface. -/
theorem native_signed_pins_paid {L L' : Fin g→Nat} (cost : D.Costed w v L)
    (geometry : X.bound.radius≤P.cur.S.radius)
    (M : BulkSelection offer) (δ ε μ : Rat)
    (_merge : M.d=Z.reach)
    (win : BulkWindow (Expansion.publicBoard T Z.steps B.scale protect X.scaffoldPalette
      rad₀ degree₀ width₀ α α1 rate room₀ thin₀)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ Z.loss ε μ)
    (Y : List (BulkColumn v g 5))
    (rows : ∀ q∈Y++Expansion.nativePinColumns T Z.steps B.scale protect rad₀ degree₀ width₀
      α α1 rate room₀ thin₀ offer,q.Read _ M.d M.k M.ω M.σ δ Z.loss)
    (old : M.old=X.skeletonEdges) (sk : M.sk=X.occupied) (ex : M.Z=J.book.pin.exceptional)
    (radius : M.radius=rad₀) (ζ : M.ζ=C.ζ)
    (inflate : C.ζ*(α^3*floor₀⁻¹*J.M)≤bill₀/4)
    {u C₀ : Rat} {k : Nat} (ready : U.Ready L' w v k u C₀)
    (V : BulkSeed.Tests R v) {q : List (List (M.namedStock bookMask).Copy)}
    (paid : Joint (M.namedStock bookMask).stock q)
    (passed : (Expansion.nativePinSeed T Z.steps B.scale protect rad₀ (BulkGauge.state _ M.d M.k M.ω) M.σ).Passed
      X (M.namedStock bookMask) V v u C₀ paid)
    (uSmall : u≤slotBankCap C.κ floor₀/8) (fees : floor₀⁻¹*α≤C₀)
    (F₀ j : Nat) (Fpos : 0<F₀)
    (bounds : let z := F₀*(v.log2.log2+1)^j
      degree₀+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ rad₀≤z)
    (exception : J.a≤admissionLimit degree₀)
    (large : PinToll.tollCutoff (11*F₀^2) (2*j) α floor₀ J.M bill₀≤v)
    (low : ∀ h∈X.hub,v≤(2*Decomp.hubQuota w K v)*h.pins)
    (δsmall : δ≤PinToll.precision α floor₀ (B.bank.scale*J.M) bill₀)
    (loss : Z.loss≤PinToll.precision α floor₀ (B.bank.scale*J.M) bill₀)
    (round : ((2*Decomp.hubQuota w K v:Nat):Rat)/((2^Z.steps:Nat):Rat)≤
      PinToll.precision α floor₀ (B.bank.scale*J.M) bill₀)
    (billPos : 0<bill₀) (billMax : bill₀≤1)
    (i : Fin g) (y : Fin v) (plain : (fun _ _=>1)∈V y) :
    let H := Expansion.provisionalPressureBoard T Z.steps B.scale protect rad₀ run reached empty gfar home geometry
      cost degree₀ width₀ α α1 rate room₀ thin₀ (BulkGauge.state _ M.d M.k M.ω) M.σ δ Z.loss ε μ win
    let Q := H.census i y _ H.plain_coeffs
    Q.factor≠0 → Box (X.paidScore ((M.namedStock bookMask).allocation paid) (Q.scaledRow v))
      (slotBankCap C.κ floor₀/4) := by
  intro H Q live
  obtain ⟨_,_,physical,guest,poly⟩ := signed_pin_source_envelopes J B T Z protect activ M
    old sk ex radius F₀ j Fpos bounds exception
  have z0 : 0≤M.ζ := ζ ▸ C.ζ0
  have zpay : M.ζ*(α^3*floor₀⁻¹*J.M)≤bill₀/4 := ζ ▸ inflate
  have p := Expansion.settled_pin_score_paid T Z.steps B.scale protect rad₀ degree₀ width₀
    α α1 rate room₀ thin₀ offer run reached empty gfar home geometry cost M δ Z.loss ε μ win rfl Y rows
    bookMask ready billPos billMax V paid passed X.valid fees (fun h=>low h.val h.property)
    physical guest z0 poly large δsmall loss round zpay i y plain live
  apply p.weaken
  change u+6*(slotBankCap C.κ floor₀/48)≤slotBankCap C.κ floor₀/4
  grind

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
