module
public import BHPT.PathCaseAMarkedMenuJoin
public import BHPT.PathCaseAOldPairBudget

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Decomp.Stage PinMerge FrozenHubCopies PinColor Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition BulkSnapshot
variable {v g K w l c t : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold v) {D : AtomDecomposition W.family K}
    {R : D.Expansion} {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (lo D₀ : Nat) (low : ∀ h∈X.hub,v≤lo*h.pins)
    (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀) (tag : Fin c)
    (M : BulkSelection A) {Z : List (Fin v)} {r : Nat} (same : A.mask=X.actualPinPool Z r)
    {b : Nat} {δ e : Rat} (few : g≤2*v) (logs : 16≤v.log2)
    (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2)
    (b0 : 0<b) (e0 : 0≤e) (e1 : e≤1) (δ1 : δ≤1)
    (budget : 3+2*(P.bank.scale*A.upper)≤(b:Rat))
    (read : ∀ u∈S.pathLinkColumns X A lo low D₀ degree tag,u.Read P M.d M.k M.ω M.σ δ e)
    (seat : SeatPlan R v) {ρ α C τ : Rat} (ink : BulkInk c)
    (supp : InkSupply P ink (X.scaffoldPalette.ground X.hub r) ρ)
    (pos : 0<ρ) (α0 : 0≤α) (rate : (v:Rat)*seat.p≤α)
    (T : AnchorTags v g) (bound : T.Bounded C)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : S.D.Costed t v L') (dom : D.Recrop S.D)
    (varCap : Nat) (drift : (M.namedStock same).DriftBasis (X.pinRow (S.D.tariff [])) varCap)
    (primary : S.D.RowPrice (S.D.tariff []) v v (5*K) (12*v))
    (direct : S.D.RowPrice (S.D.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (qp : sparseCut 4 (5*K) varCap τ (ρ⁻¹*α)≤v)
    (gd : priceLimit 4 24 48 τ (2*(ρ⁻¹*α*C^3))≤v)

local notation "ground" => (X.scaffoldPalette.ground X.hub r)
local notation "st" => (BulkGauge.state P M.d M.k M.ω)
local notation "B" => (M.namedStock same)
local notation "pins" =>
  (seat.pairPinMenu ground P ink st M.σ cost dom supp pos α0 rate X B drift primary τ0 qp)
local notation "gates" =>
  (seat.oldGateMenu ground P ink st M.σ cost base dom supp pos α0 rate T bound X B direct τ0 gd)
local notation "charges" =>
  (S.pathOldChargeMenu X A lo low D₀ degree tag M same few logs sc cheap b0 e0 e1 δ1 budget read)

variable {L₀ : Fin g→Nat} {err C₀ : Rat} {exp : Nat}
    (err0 : 0<err) (ready : S.D.Ready L₀ w v exp err C₀)
    (mark : Fin D.jobs.length→Nat→Bool)

local notation "seed" => (X.pathPriorSeed (R:=R) A M ink r seat.p seat.law seat.trials)
local notation "masked" => (BulkSeed.pathMaskedPins seed mark X B ready err0)

noncomputable def pathOldObservedBounded : List (PinSample.Alarm (B).stock) := ((pins++gates)++charges)++masked

local notation "All" => (S.pathOldObservedBounded X A lo D₀ low degree tag M same few logs sc cheap b0
  e0 e1 δ1 budget read seat ink supp pos α0 rate T bound cost base dom varCap drift primary direct τ0 qp gd err0 ready mark)

theorem path_old_bounded_room (v2 : 2≤v) (exp4 : 4≤exp) : ((All).map PinSample.Alarm.cost).sum≤1/2 := by
  have p := seat.path_pair_pin_toll ground P ink st M.σ cost dom supp pos α0 rate X B drift primary τ0 qp v2
  have q := seat.old_gate_fee ground P ink st M.σ cost base dom supp pos α0 rate T bound X B direct τ0 gd logs
  have t := S.path_old_charge_menu_room X A lo low D₀ degree tag M same few logs sc cheap
    b0 e0 e1 δ1 budget read
  have u := (seed).path_masked_pin_cost mark X B ready err0 v2 exp4
  simp only [pathOldObservedBounded,List.map_append,List.sum_append]
  exact Rat.le_trans (rat_add_le (rat_add_le (rat_add_le p q) (Rat.le_of_lt t)) u) (by decide +kernel)

theorem path_old_bounded_masked_paid {q : List (List (B).Copy)} (paid : PinSample.Joint (B).stock q)
    (ok : ∀ a∈All,a.signal q=false) (i : Fin g) (y z : Fin v) :
    X.Reviewed B paid v err C₀ ⟨i,((seed).pathOrdinaryPair mark i y z).raw⟩ :=
  BulkSeed.path_masked_pin_paid (seed) mark X B ready err0 paid (fun a m=>ok a (List.mem_append_right _ m)) i y z

theorem path_old_bounded_main_paid {q : List (List (B).Copy)}
    (ok : ∀ a∈All,a.signal q=false) :
    (∀ a∈pins,a.signal q=false) ∧ (∀ a∈gates,a.signal q=false) ∧ (∀ a∈charges,a.signal q=false) :=
  ⟨fun a m=>ok a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))),
   fun a m=>ok a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m))),
   fun a m=>ok a (List.mem_append_left _ (List.mem_append_right _ m))⟩

end BHPT.AtomPrep.Parity.Program
