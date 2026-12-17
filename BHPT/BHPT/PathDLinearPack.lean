module
public import BHPT.PathDLinearSetup

@[expose] public section

/-! End-to-end payment from ordinary pre-D counts. Neither a D
selection nor a stochastic product-mean verification is a premise.
The original book's unmeasured seed picks are discarded. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip NativeSplit Wire Engine

variable {c d k b n m t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I} {U : Orders c d k}
  {D : DBook I L S.remainder (U.middle b) (U.pending b)}
  {Y : EBook I S.remainder t} {J : FProgram (hostOrder b) (U.long b) n} {V : LongRows J I}
  {s : EScale b (U.middle b) (U.pending b) n m t}


theorem paid_from_c_counts_live {u f o a χ z v F p α ξ g : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (C0 : Arm.Measured D F s.initial ξ g)
    (A : Arm.Draw b (U.middle b) (U.pending b) F p ξ)
    (margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α ξ g s.initial
      ledger.w width.a width.r v o a χ z ((A.excess:Rat)+(A.N:Rat)*A.ε)
      (((4*A.drop:Nat):Rat)+(A.N:Rat)*A.ε))
    (margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v)
    (x0 : width.before .x=f) (y0 : width.before .y=f)
    (fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
      width.ρ width.κ width.e f (width.before .z) width.r o a χ z)
    (capacity : U.middle b<(U.pending b/4+1)*ledger.r)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (PaidCrops I) := by
  let R := Arm.draw A C0
  have flat : Arm.Flat D R p := Arm.rate_flat A C0
  have forecast := Arm.from_census flat C0 margins
  exact paid_from_early_live large start clean guests h ok budget width ledger R A.size forecast
    margin x0 y0 fit capacity frozen counts scatter anchor long stars support

theorem pack_from_c_counts_live {u f o a χ z v F p α ξ g : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (C0 : Arm.Measured D F s.initial ξ g)
    (A : Arm.Draw b (U.middle b) (U.pending b) F p ξ)
    (margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α ξ g s.initial
      ledger.w width.a width.r v o a χ z ((A.excess:Rat)+(A.N:Rat)*A.ε)
      (((4*A.drop:Nat):Rat)+(A.N:Rat)*A.ε))
    (margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v)
    (x0 : width.before .x=f) (y0 : width.before .y=f)
    (fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
      width.ρ width.κ width.e f (width.before .z) width.r o a χ z)
    (capacity : U.middle b<(U.pending b/4+1)*ledger.r)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_c_counts_live large start clean guests h ok budget width ledger C0 A margins margin x0 y0 fit capacity frozen counts scatter anchor long stars support
  exact paid.finish

theorem pack_from_c_counts {u f o a χ z v F p α ξ g : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Sweep.exclusive L I S.W)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (C0 : Arm.Measured D F s.initial ξ g)
    (A : Arm.Draw b (U.middle b) (U.pending b) F p ξ)
    (margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α ξ g s.initial
      ledger.w width.a width.r v o a χ z ((A.excess:Rat)+(A.N:Rat)*A.ε)
      (((4*A.drop:Nat):Rat)+(A.N:Rat)*A.ε))
    (margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v)
    (x0 : width.before .x=f) (y0 : width.before .y=f)
    (fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
      width.ρ width.κ width.e f (width.before .z) width.r o a χ z)
    (capacity : U.middle b<(U.pending b/4+1)*ledger.r)
    (frozen : FrozenMasks Y s.Q)
    (counts : OldCount Y s.initial s.w s.oldErr)
    (scatter : scatteredEnds Y s.scatter)
    (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
    (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
    (stars : ∀ a i r,Near (requestsOn Y.side (FStock.named L a i) r (requestsOf J):Rat)
      s.long s.jerr)
    (support : FSupport L S.remainder J Y.side U.h U.l s.Δ s.ΔD s.α s.τ) :
    Nonempty (Packing b Fam) :=
  pack_from_c_counts_live large start (S.clean clean) guests h ok budget width ledger C0 A margins margin x0 y0 fit capacity frozen counts scatter anchor long stars support

end BHPT.PathCase.StageG
