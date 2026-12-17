module
public import BHPT.PathChestDMeasured

@[expose] public section

/-! A pre-D formulation of the remaining path obligation. All required
counts on this interface are ordinary cardinalities on one fixed C
remainder. The only D forecasts left are per-edge and per-free-slot
intensities of the same menu. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip NativeSplit Wire Engine

variable {c d k b n m t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I} {U : Orders c d k}
  {D : DBook I L S.remainder (U.middle b) (U.pending b)}
  {Y : EBook I S.remainder t} {J : FProgram (hostOrder b) (U.long b) n} {V : LongRows J I}
  {s : EScale b (U.middle b) (U.pending b) n m t}

structure DWidth (U : Orders c d k) (s : EScale b (U.middle b) (U.pending b) n m t)
    (u : Rat) where
  ρ : Rat
  κ : Rat
  e : Rat
  a : Rat
  r : Rat
  before : Role → Rat
  ru : 0≤ρ ∧ ρ≤1
  ku : 0≤κ ∧ κ≤1
  endpoints : ρ*s.initial=s.d
  eq : ∀ i,rowFactor κ i*before i=U.finalRates b i
  e0 : 0≤e
  a0 : 0≤a
  r0 : 0≤r
  α0 : 0≤s.α
  β0 : 0≤s.β
  lo : s.α+e≤ρ
  hi : ρ+e≤s.β
  edge : (b:Rat)*(8*e)+a≤s.z-s.ΔD*(hostOrder b:Rat)
  slot : ((U.middle b):Rat)*(4*e)+r≤u-s.ΔD*(hostOrder b:Rat)

theorem paid_from_visible_live {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (menu : MenuPlan D.roster.templates 8 18 s.ΔD)
    (width : DWidth U s u)
    (visible : DVisible D (remain menu.T menu.w) width.ρ width.κ width.e)
    (pre : tracks L S.remainder D.pending (freeWalls D)
      (StageG.rate (fun _ => s.initial) s.initial width.before) width.a)
    (rows : actualRows L D.pending (freeWalls D) width.before width.r)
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
  have plans := DVisible.forecast menu visible (show 0<b by omega) width.ru width.ku
    ⟨Rat.le_of_lt ok.rates.d0,ok.d1⟩ du width.endpoints width.eq width.e0 width.a0 width.r0
    pre rows width.edge width.slot
  have band := DVisible.band menu visible width.α0 width.β0 width.lo width.hi
  exact paid_from_D_live large start clean guests h ok budget menu plans band frozen counts scatter
    anchor long stars support

theorem pack_from_visible_live {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (menu : MenuPlan D.roster.templates 8 18 s.ΔD)
    (width : DWidth U s u)
    (visible : DVisible D (remain menu.T menu.w) width.ρ width.κ width.e)
    (pre : tracks L S.remainder D.pending (freeWalls D)
      (StageG.rate (fun _ => s.initial) s.initial width.before) width.a)
    (rows : actualRows L D.pending (freeWalls D) width.before width.r)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_visible_live large start clean guests h ok budget menu width visible pre rows frozen counts scatter anchor long stars support
  exact paid.finish

theorem pack_from_visible {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Sweep.exclusive L I S.W)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (menu : MenuPlan D.roster.templates 8 18 s.ΔD)
    (width : DWidth U s u)
    (visible : DVisible D (remain menu.T menu.w) width.ρ width.κ width.e)
    (pre : tracks L S.remainder D.pending (freeWalls D)
      (StageG.rate (fun _ => s.initial) s.initial width.before) width.a)
    (rows : actualRows L D.pending (freeWalls D) width.before width.r)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (Packing b Fam) :=
  pack_from_visible_live large start (S.clean clean) guests h ok budget menu width visible pre rows frozen counts scatter anchor long stars support

end BHPT.PathCase.StageG
