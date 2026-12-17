module
public import BHPT.PhysicalAggregate

@[expose] public section

/-! The adaptive alarm and both anchor forecasts use the registered
pre-anchor data, even though the checked board itself carries labels. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Decomp BulkSnapshot
variable {v g K c t w c₀ pair cap b d k : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (S : SeatPlan R v)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C α ρ τ η : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v}
    (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.Posted P pair cap b N) (reach : N.Reaches Z tr) (empty : ∀ i,(A.cur.A i).1=0)
    {limit L : Fin g→Nat} (cost : D.Costed w v limit) (base : U.Costed t v L) (dom : D.Recrop U)
    (w0 : 0<w) (few : g≤2*v)
    {home : List (HubPlacement v g)} {r : Nat}
    (Q : BulkGround (rosterHome home) r) (B : BulkPaint v g c) (I : BulkInk c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    (homes : home=H.bank.roster) (dist : r=H.reach)
    (ground : Q.banned=H.ground.banned) (paint : B=H.paint)
    (ink : I=H.ink) (state : st=H.status) (tape : σ=H.tape)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (bound : ((aux P).tags st σ).Bounded C)
    (path : ∀ i,H.Rails k pair cap b d i)
    (full : ThreeRows H P k η) (room : rowLoss v d C η≤(v:Rat)/2) (e0 : 0≤η)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (terms : DegreeTerms D v c₀ p)
    (τ0 : 0<τ) (large : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C^3)))≤v)
    (pass : ∀ a∈S.predecessorMenu Q B I st σ N bal
      cost base dom supply pos α0 rate _ bound k fit τ0 large,a.fail Z tr=false)

include w0 few ok reach empty path full room e0 price terms pass homes dist ground paint ink state tape in
theorem pair_mean_on (f : Edge v) :
    (v:Rat)*S.pairCompensator Q B I st σ N f tr ≤
    S.pairBank Q B I st σ A ((aux P).tags st σ) f+
      (v:Rat)^2*τ + 2*driftBill v d w c₀ (ρ⁻¹*α) C η := by
  subst home r B I st σ
  have eq : Q=H.ground := by
    have f : ∀ u t : BulkGround (rosterHome H.bank.roster) H.reach,u.banned=t.banned→u=t := by
      rintro ⟨a,b,c⟩ ⟨u,v,w⟩ eq
      cases eq
      rfl
    exact f _ _ ground
  subst Q
  exact S.pair_mean_to_bank H P N bal ok reach empty cost base dom w0 few supply pos α0 rate
    bound path full room e0 price fit terms τ0 large pass f

end BHPT.AtomPrep.PinMerge.SeatPlan

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r n w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (J : TipBook R X n)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    (A : BulkHubOffer B X.hub) (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (modest : U.Modest (U.tariff [.direct]) (24*v))

    (hcap : a≤1)
    (owner : A.profile=J.book.pin.O) (ζ0 : 0≤M.ζ)
    (old : ∀ i,(D i).old=(U i).old) (shape : P.base=(J.law none).first)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {d₀ : Nat} (hostdegree : ∀ x,(rosterIncidence X.hub (.inl x)).length≤d₀)
    {δ e : Rat} (e0 : 0≤e) (δ0 : 0≤δ)
    (read : ∀ l : BulkColumn v g c,l∈(X.physicalColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest hcap) → l.Read B M.d M.k M.ω M.σ δ e)
    (g₀ b₀ : Nat)
    (guard : ∀ h∈X.hub,(guardTargets X.hub M.old M.sk M.Z M.radius h).length≤g₀)
    (ban : ∀ z,(directBan P z).length≤b₀)
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (init : NativeAnchorState D v O E) {τ₀ τ₁ : Rat}
    (bank : let st := BulkGauge.state B M.d M.k M.ω
      ∀ f : Edge v,J.seat.pairBank Q B I st M.σ init ((aux P).tags st M.σ) f ≤
        J.seat.oldEstimate Q B I st M.σ ((aux P).tags st M.σ) X (M.namedStock same) f +
          (v:Rat)^2*(Decomp.Stage.skeletonFee v w (ρ⁻¹*α)+τ₀+τ₁))


variable {p η τ : Rat} {good : D.Sound} {last : NativeAnchorState D v O E} {W : List (Fin g)}
    {tr : Trace v} (N : NativeAnchorRun good p init W) (bal : init.cur.todoBalance W)
    {pair cap b d k c₀ : Nat}
    (G : BulkBoard R v c)
    (ok : G.Posted P pair cap b N) (reach : N.Reaches last tr) (empty : ∀ i,(init.cur.A i).1=0)
    (homes : X.hub=G.bank.roster) (dist : r=G.reach)
    (ground : Q.banned=G.ground.banned) (paint : B=G.paint)
    (inkEq : I=G.ink) (state : BulkGauge.state B M.d M.k M.ω=G.status) (tape : M.σ=G.tape)
    (w0 : 0<w) (few : g≤2*v)
    (path : ∀ i,G.Rails k pair cap b d i)
    (full : ThreeRows G P k η) (room : rowLoss v d C η≤(v:Rat)/2) (η0 : 0≤η)
    (simple : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (terms : DegreeTerms D v c₀ p)
    (τ0 : 0<τ) (large : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(ρ⁻¹*α*C^3)))≤v)
    (pass : let st := BulkGauge.state B M.d M.k M.ω
      ∀ t∈J.seat.predecessorMenu Q B I st M.σ N bal cost base dom supply pos α0 rate
        _ (H.bounded st M.σ) k price τ0 large,t.fail last tr=false)

noncomputable def totalDebit (α ρ a C δ e η τ₀ τ₁ τ : Rat) (w d c₀ d₀ : Nat) : Rat :=
  X.physicalDebit J A M q g₀ b₀ C α ρ a δ e d₀ +
  (v:Rat)^2*(Decomp.Stage.skeletonFee v w (ρ⁻¹*α)+τ₀+τ₁+τ) +
  2*driftBill v d w c₀ (ρ⁻¹*α) C η

private theorem paid_scalar {v x y z a b c d : Rat}
    (u : x≤y+v*c+d) (t : y-z≤a+v*b) : x-z≤a+v*(b+c)+d := by grind

include read guard ban price old shape owner ζ0 e0 δ0 hostdegree bank w0 few ok reach empty path
    full room η0 simple terms pass homes dist ground paint inkEq state tape in
theorem compensator_paid (f : Edge v) (clear : f.low∉Q.banned (.inl f.high)) :
    (v:Rat)*J.seat.pairCompensator Q B I (BulkGauge.state B M.d M.k M.ω) M.σ N f tr -
    J.seat.pairTarget f ≤ X.totalDebit J A M q g₀ b₀ α ρ a C δ e η τ₀ τ₁ τ w d c₀ d₀ := by
  let st := BulkGauge.state B M.d M.k M.ω
  have t := X.bank_uniform J Q I P H supply pos cost base dom α0 rate A M same q low D₀ degree
    modest hcap owner ζ0 old shape price hostdegree e0 δ0 read g₀ b₀ guard ban init bank f clear
  have h := J.seat.pair_mean_on G P N bal ok reach empty cost base dom w0 few Q B I st M.σ
    homes dist ground paint inkEq state tape supply pos α0 rate (H.bounded st M.σ)
    path full room η0 simple price terms τ0 large pass f
  exact paid_scalar h t

end BHPT.AtomPrep.AtomDecomposition.Scaffold
