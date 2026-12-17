module
public import BHPT.SmallCoreSelectedLightOpening
public import BHPT.SmallCoreSelectedLightPhysical
public import BHPT.SmallCoreSelectedActualComposer
public import BHPT.SmallCoreSelectedActualLight
public import BHPT.SmallCoreSelectedMarketCast
public import BHPT.SmallCoreSelectedLightAux

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected HeavyDateRoster ExceptionalSelected.Light SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
    (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "W" => Z.restLabels
local notation "V" => (P.family Z A)
local notation "C" => (SelectedInputFamily.cells Z A)
local notation "T" => (fun i : Fin K=>Z.exceptionalFamily (A.U.get i))

set_option maxHeartbeats 3500000 in
/-- Native light completion from the one heavy trace. Every compensator
and stop bound is read from the same executed, fully guarded finite law. -/
theorem native_light_rollout : Z.NativeLightRollout A P := by
  intro k d μ ν B I nk sm paint tail
  dsimp only
  intro bracketLo bracketHi caps originalRooted fair loads opened
  let hRoster := (V).roster Z A paint
  let ids := (V).lightIds Z A
  let J := HeavyDateRoster.jobs Z hRoster C
  let tariff := SelectedInputFamily.actualTariff Z k
  let valid := lightNativeValid Z hRoster («W»:=W) tail.pairs (P.oldQ Z A paint) (P.heavyAmbient Z A)
    tariff (P.initialHeadQuote Z A paint) [] [] (P.initialPassiveQuote Z A paint) K d ids
  let start := LightWorld.start Z tail opened.guard.tipBook
  have ne : A.U≠[] := by
    have h := I.shape
    intro e
    rw [e,List.length_nil] at h
    omega
  have deep := Z.actual_deep_roster A.peel I.scale I.ok ne I.shape
  have huge : 1000000≤K := Nat.le_trans (by decide +kernel) deep
  let L := (V).light_physical Z A I.shape (P.prices Z A) huge paint
  obtain ⟨ready,offer⟩ := P.light_actual_setup Z A paint I sm L tail caps bracketHi loads opened
  let rates := (V).native_scales_for Z A B I (P.prices Z A) (P.ambient_scope Z A) ids paint
    (P.initialHeadQuote Z A paint) (P.initialPassiveQuote Z A paint)
    (fun x _=>P.head_quote_bound Z A paint x) (fun x _=>P.passive_quote_bound Z A paint I.scale x)
  have props (xs) (world : Z.LightWorld (t:=K)) (h : valid xs world) :
      world.meter.Caps K p ∧ (∀ x∈A.U,world.load Z x≤10300*K) ∧
        ∀ x∈A.U,(targetsInto (Z.internalDebits++world.history) W x).length≤K/10^90 :=
    light_native_properties Z hRoster tail.pairs rates h
  obtain ⟨r,r0,lo,hi,_,_,_,heavyLo,heavyHi⟩ :=
    light_market_cast (Q:=A.U) (loads:=tail.loads) huge ⟨bracketLo,bracketHi⟩
      (fun x hx=>by obtain ⟨c,hc⟩ := locate_cell Z A hx;exact loads c x hc)
  have auxPay (x : Fin N) (hx : x∈A.U) : mass ids (fun i=>original_aux_bill Z (J i) x)≤10^33*K :=
    P.light_aux_bill Z A paint x hx
  obtain ⟨out,done,full,overlap⟩ := (V).finish_actual_light Z A paint tail.pairs valid offer
    start ready r r0 lo hi deep μ ν fair bracketLo bracketHi heavyLo heavyHi rfl
    L.donors (P.oldQ Z A paint) rates.off L.stock L.minSite originalRooted props auxPay
  have none : out.pending=[] := List.append_cancel_left (show out.done++out.pending=out.done++[] by
    rw [out.all,List.append_nil,done])
  have finished := out.intact
  rw [none] at finished
  obtain ⟨last,bill⟩ := finished.2.2.2
  refine ⟨out.last,?_,⟨last.guard,bill⟩,full,overlap⟩
  exact ⟨Eq.mp (congrArg (fun iseq=>Z.LightRun J A.U W iseq start out.last) done) out.exact⟩

end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
