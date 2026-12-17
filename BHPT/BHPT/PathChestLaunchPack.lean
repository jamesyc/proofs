module
public import BHPT.PathChestLaunchForecast

@[expose] public section

/-! Starting at the C remainder, a single D sample with the frozen
measurements suffices. A correct E tilt and an E packet are outputs:
no premise quantifies over the D outcome or any later sample. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {c d k b n m t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I} {U : Orders c d k}
  {D : DBook I L S.remainder (U.middle b) (U.pending b)}
  {Y : EBook I S.remainder t} {J : FProgram (hostOrder b) (U.long b) n} {V : LongRows J I}
  {s : EScale b (U.middle b) (U.pending b) n m t}

theorem paid_from_D_live {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (menu : MenuPlan D.roster.templates 8 18 s.ΔD)
    (plans : DForecast D (remain menu.T menu.w)
      (StageG.rate (fun _ => s.d) s.d (U.finalRates b)) (U.finalRates b) s.z u s.ΔD)
    (band : RateBand S.remainder (remain menu.T menu.w) s.α s.β)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (PaidCrops I) := by
  obtain ⟨hb,du⟩ := U.market_rates large
  obtain ⟨old,price⟩ := price_old Y D.roster.templates frozen counts band ok.rates
  obtain ⟨P,_,tr,rows,held,read,cells⟩ := pay_gridD_E_census Y J menu plans
    (U.menuLarge large) (Nat.div_le_self _ _) guests (Nat.div_le_self _ _) frozen price
  obtain ⟨E,M,names,sep,reg,target,legal,forecast⟩ :=
    forecast_from_D_live ok h start guests anchor long scatter tr old read cells clean budget hb du
      rows stars band support held
  let packet : EPacket U S D P V t := ⟨E,names,sep,reg,target,s.Δ,M,legal,forecast⟩
  exact paid_E_live U S large start clean packet (rows.relax budget.census.2)

theorem pack_from_D_live {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (menu : MenuPlan D.roster.templates 8 18 s.ΔD)
    (plans : DForecast D (remain menu.T menu.w)
      (StageG.rate (fun _ => s.d) s.d (U.finalRates b)) (U.finalRates b) s.z u s.ΔD)
    (band : RateBand S.remainder (remain menu.T menu.w) s.α s.β)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_D_live large start clean guests h ok budget menu plans band frozen counts scatter anchor long stars support
  exact paid.finish

theorem pack_from_D {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Sweep.exclusive L I S.W)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (menu : MenuPlan D.roster.templates 8 18 s.ΔD)
    (plans : DForecast D (remain menu.T menu.w)
      (StageG.rate (fun _ => s.d) s.d (U.finalRates b)) (U.finalRates b) s.z u s.ΔD)
    (band : RateBand S.remainder (remain menu.T menu.w) s.α s.β)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (Packing b Fam) :=
  pack_from_D_live large start (S.clean clean) guests h ok budget menu plans band frozen counts scatter anchor long stars support

end BHPT.PathCase.StageG
