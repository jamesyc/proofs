module
public import BHPT.PhysicalChosen
public import BHPT.TerminalNativePinColumns

@[expose] public section

/-! One native receipt covers both the point census and the two-site
directed report. The identity is only charged for live multipliers.
The earlier pin column schedule, regardless of the resulting endpoint,
is already large enough. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)

variable (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

theorem settled_pin_debit {L L' : Fin g→Nat} (cost : D.Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (rows : ∀ q∈nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {Y₀ : List (Fin v)} {r₀ k : Nat} (mask : offer.mask=X.actualPinPool Y₀ r₀)
    {z C₀ bill : Rat} (ready : U.Ready L' w v k z C₀) (bill0 : 0≤bill)
    (small : PinFill.base v J.a J.M≤1/4)
    {Q D₁ s : Nat} (low : ∀ h : X.HostHub,v≤Q*h.val.pins)
    (degree : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤D₁)
    (skel : ∀ j,(M.sk j).length≤s)
    (z0 : 0≤M.ζ)
    (price : M.limit Q (M.guardCap D₀ D₁ s) (3*((D₀+1)^r+(b+2*(D₀+1)^r)))
      α C.jointFloor J.M e δ (PinFill.cost v J.a J.M)≤bill)
    {q : List (List (M.namedStock mask).Copy)} (paid : Joint (M.namedStock mask).stock q) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
    ∀ i, ∀ L : BulkReport H i, Box (H.pinDeviation X (M.namedStock mask) paid v L) z →
      L.factor≠0 → Box (X.paidScore ((M.namedStock mask).allocation paid) (L.scaledRow v)) (z+6*bill) := by
  intro H i L centre live
  have eq := settled_pinSeed_eq T t scale protect r run reached empty gfar home rad
    cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
  have source (a : Fin D.jobs.length) : (H.cell a).source=J.seat.law a :=
    congrFun (congrArg (fun S : BulkSeed R v 5 => S.law) eq) a
  have typed : BulkReport.Typed (B:=H) X offer J.book J.b0 J.b1 J.m1 := ⟨profile,source⟩
  have obs := L.observed_book X M J.book J.b0 J.b1 J.m1 J.k0 J.gap typed rfl
    (nativePinLibrary T t scale protect r D₀ b α α1 rate cap thin) rfl rows live
  have sparse : H.Sparse := fun x=>Nat.le_trans (thin x) (Nat.le_add_right _ _)
  have p0 : 0≤J.M := Rat.le_trans (by decide) J.m1
  have test := L.test_book X M J.book J.b0 J.b1 J.m1 typed small obs sparse low cap degree skel
    z0 p0 win.loss price
  have capProfile (h : X.HostHub) (y : Fin v) : Box (offer.profile h.val.site y) J.M := by
    rw [profile]
    exact J.book.pin.absolute _ _
  have mean := L.forecast_test X M mask rfl rfl J.M δ e bill p0 capProfile win.loss bill0 ready cost J.same test
  change Box (X.forecast (M.namedStock mask) (L.scaledRow v)) (6*bill) at mean
  unfold BulkBoard.pinDeviation at centre
  have total := centre.add mean
  rwa [Rat.sub_add_cancel] at total

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c}
variable {r d pair cap b : Nat} {P : NativeAnchorPaint v g c}

namespace BulkReport
variable (T : BulkReport B i)

/-- A factor-zero report pays no conditional forecast. The two sources
share the original native prefix, so no extra concentration is needed. -/
theorem bank_live {e : Rat} (early : B.Earlier) (base : B.NewBase P i)
    (path : B.Rails r pair cap b d i) (quotes : B.AllRows P r d i p e)
    (names : B.label=Z.cur.label)
    (A0 : U.Scaffold v) {Y : List (Fin v)} {u : Nat}
    (J : ActualHubAllocation A0.hub (A0.actualPinPool Y u))
    (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : B.Posted P pair cap b M) (hit : M.Reaches Z tr)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (dom : D.Recrop U) (bound : T.peak≤C) (keep : A0.extendsOld J B.label)
    {s t : Rat} (sk : Box (A0.skelScore (T.scaledRow v)) s)
    (pin : T.factor≠0→Box (A0.paidScore J (T.scaledRow v)) t)
    (res : Box (T.update U M tr) err)
    (t0 : 0≤t) (e0 : 0≤e) :
    T.Banked (s+t+(err+6*e)) := by
  by_cases live : T.factor≠0
  · exact T.bank early base path quotes names A0 J M bal ok hit ready cost dom bound keep sk (pin live) res e0
  have upper {z b : Rat} (h : Box z b) : 0≤b := by obtain ⟨_,_⟩ := h;grind
  exact T.of_scaled cost ready.pos (Rat.add_nonneg (Rat.add_nonneg (upper sk) t0)
    (Rat.add_nonneg (upper res) (Rat.mul_nonneg (by decide) e0))) (fun n=>False.elim (live n))

end BulkReport
end BHPT.AtomPrep.PinMerge
