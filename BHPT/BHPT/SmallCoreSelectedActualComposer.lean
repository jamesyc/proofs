module
public import BHPT.SmallCoreSelectedNativeReached
public import BHPT.SmallCoreSelectedLightStartCredit
public import BHPT.SmallCoreExceptionalHeavyTrueEntry
public import BHPT.SmallCoreActualCoreCutoff

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected Regular.Layout.SpreadMarch
open HeavyDateRoster ExceptionalSelected.Light
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
    (Z : Layout G F D n Paper.R Paper.δ β p qual)
local notation "N" => (m+1+p)
local notation "W" => Z.restLabels
local notation "Tariff" => (SelectedInputFamily.actualTariff Z)

variable (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A)
local notation "K" => A.U.length
local notation "T" => (fun i : Fin K =>Z.exceptionalFamily (A.U.get i))
local notation "V" => (P.family Z A)
local notation "C" => (SelectedInputFamily.cells Z A)

/-- The sole remaining quantified step is a whole light rollout on the
actual already reached heavy tape. Its dependent type pins the prefix,
passive tariff, real ledger, cells and all original source names. -/
def NativeLightRollout : Prop :=
  ∀ {k d μ ν : Nat} {B : Z.AuxPrefixBook A.M A.pre A.peelPaid},
    Z.SpreadStart A B k → n≤k → d≤K →
    ∀ (kind : ∀ i : Fin K,Fin ((T i).order)→Fin 3)
      (tail : Z.HeavyWorld K),
      let H := (V).roster Z A kind
      let ht := Tariff k
      10000*K≤μ+ν → μ+ν≤10009*K →
      tail.meter.Caps K p →
      (∀ y∈W,forestLoad (Z.lightOriginalCredits H C W ((V).lightIds Z A)) y≤
        forestLoad tail.meter.selectedChildren y) →
      (V).Fair Z A (fun i=> !(V).heavy i) kind ν 27 →
      (∀ c x,x∈C c→μ-10*K≤tail.loads x ∧ tail.loads x≤μ+22*K) →
      ∀ (opened : NativeLoop Z H (before:=P.oldQ Z A kind) («C»:=C) («W»:=W)
          (back:=P.heavyAmbient Z A) (tariff:=ht) (baseHeads:=P.initialHeadQuote Z A kind)
          (degreeOther:=[]) (tipOther:=[]) K d (P.initialPassiveQuote Z A kind) ((V).lightIds Z A) tail),
        ∃ last : Z.LightWorld (t:=K),
          Nonempty (Z.LightRun (jobs Z H C) A.U W ((V).lightIds Z A)
            (LightWorld.start Z tail opened.guard.tipBook) last) ∧
          (∃ fin : NativeGuard Z H («C»:=C) (Q:=A.U) («W»:=W) (P.oldQ Z A kind) (P.heavyAmbient Z A)
            ht (P.initialHeadQuote Z A kind) (10^200) [] [] [] (last.carrier Z tail.pairs),
            fin.tipBook.Perm last.invoice) ∧
          (∀ x∈A.U,9800*K≤last.load Z x ∧ last.load Z x≤10200*K) ∧
          (∀ x∈A.U,∀ y∈A.U,y≠x→mass last.paidMarks (LightMark.pair x y)≤2*K)

omit A P in
set_option maxHeartbeats 2800000 in
theorem finish_selected_from_rollout
    (roll : ∀ (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A),Z.NativeLightRollout A P) :
    Z.FinishSelected := by
  intro k A B sc ok beta passive nk high shape positive half sizes largest real init cap massCap contact debts forecast
  have start : Z.SpreadStart A B k :=
    ⟨sc,ok,beta,passive,shape,half,high,sizes,real,init,cap,massCap,contact,debts,forecast⟩
  obtain ⟨P,M,D,C₀,d,opening,small,_⟩ := NamedSelectedPrefix.true_opening_from_native Z A start
  obtain ⟨paint,μ,ν,bracket,hf,lf,heavy,h,established,capH,tips,_,loads,pair⟩ :=
    P.execute_from_true_entry_with_caps Z A start M D C₀ opening small
  have credits := P.initial_light_credits Z A paint opening.selected h
  obtain ⟨last,⟨l⟩,⟨g,same⟩,lightLoads,lightPair⟩ :=
    roll A P start nk small paint heavy bracket.1 bracket.2 capH credits lf loads established
  have ne : A.U≠[] := by
    intro e
    rw [e,List.length_nil] at shape
    omega
  have big (i : Fin A.U.length) : 2≤(Z.exceptionalFamily (A.U.get i)).size :=
    (Z.exceptional_profile sc ok A.peel.remain _ (List.get_mem _ i)).1
  exact P.finish_reached_native Z A nk ne big paint hf lf M h pair established.guard.tipBook
    tips l g same lightLoads lightPair

end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Regular.Paper
theorem actual_core_from_rollout (n : Nat) (large : jointOrder actualScale≤n)
    (roll : ∀ {g m p : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
      {β : Rat} {qual : Fin (m+1)→Bool}, ∀ (Z : Layout G F D n R δ β p qual)
      (A : Z.NativeAuxTape) (P : Z.NamedSelectedPrefix A), Z.NativeLightRollout A P) :
    NormalCoreBranch (coreFactor actualScale) n :=
  core_of_selected_finish n large (fun Z=>Z.finish_selected_from_rollout (roll Z))
end BHPT.SmallCore.Regular.Paper
