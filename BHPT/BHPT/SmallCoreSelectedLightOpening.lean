module
public import BHPT.SmallCoreExceptionalLightPhysicalOffer
public import BHPT.SmallCoreExceptionalHeavyTrueEntry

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

variable (kind : ∀ i : Fin A.U.length,Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
local notation "H" => (SelectedInputFamily.roster Z A V kind)
local notation "J" => (HeavyDateRoster.jobs Z H C)
local notation "ids" => (SelectedInputFamily.lightIds Z A V)

theorem locate_cell {x : Fin N} (h : x∈A.U) : ∃ c,x∈C c := by
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp h
  refine ⟨physicalCell i,List.mem_map.mpr ⟨i,?_,eq⟩⟩
  exact mem_cellRoster.mpr rfl

set_option maxHeartbeats 2500000 in
theorem light_actual_setup {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k d μ ν : Nat}
    (I : Z.SpreadStart A B k) (sm : d≤K)
    (G : LightPhysicalScales Z H («C»:=C) (Q:=A.U) («W»:=W) K ids)
    (tail : Z.HeavyWorld K) (caps : tail.meter.Caps K p)
    (sum : μ+ν≤10009*K)
    (load : ∀ c x,x∈C c→μ-10*K≤tail.loads x ∧ tail.loads x≤μ+22*K)
    (old : NativeLoop Z H (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
      (back:=P.heavyAmbient Z A) (tariff:=SelectedInputFamily.actualTariff Z k)
      (baseHeads:=P.initialHeadQuote Z A kind) (degreeOther:=[]) (tipOther:=[])
      K d (P.initialPassiveQuote Z A kind) ids tail) :
    let valid := lightNativeValid Z H («W»:=W) tail.pairs (P.oldQ Z A kind) (P.heavyAmbient Z A)
      (SelectedInputFamily.actualTariff Z k) (P.initialHeadQuote Z A kind)
      [] [] (P.initialPassiveQuote Z A kind) K d ids
    valid ids (LightWorld.start Z tail old.guard.tipBook) ∧
      (∀ i left (S : Z.LightWorld (t:=K)),valid (i::left) S→¬S.alert Z A.U (10200*K)→
        ∃ wBan,∃ Q : HeavyDatedJob.LightChoice Z (J i) S.history A.U W [] wBan,
          ∀ B : Q.Payment,valid left (S.advance Z J i B)) := by
  let rates := (V).native_scales_for Z A B I (P.prices Z A) (P.ambient_scope Z A) ids kind
    (P.initialHeadQuote Z A kind) (P.initialPassiveQuote Z A kind)
    (fun x _=>P.head_quote_bound Z A kind x) (fun x _=>P.passive_quote_bound Z A kind I.scale x)
  have h x (xm : x∈A.U) : tail.loads x≤10300*K := by
    obtain ⟨c,hc⟩ := locate_cell Z A xm
    have cap := (load c x hc).2
    omega
  exact ⟨light_native_start Z H tail.pairs tail old rfl caps h,
    light_native_offer Z H tail.pairs rates G sm⟩
end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
