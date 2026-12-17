module
public import BHPT.PathCMeasuredReceipt
public import BHPT.PathDLinearPack

@[expose] public section

/-! The one chronological Stage C receipt plugs into the real Stage D
matching and then the already checked E/F/G consumers without independent
reshuffling of masks, endpoint census, or stock. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip NativeSplit Wire Engine
variable {c d k b n m t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I} {U : Orders c d k}
  {s : EScale b (U.middle b) (U.pending b) n m t}

theorem paid_from_c_receipt {u f o a χ z v F p α ξ g : Rat}
    (J : LaunchDeck L S (U.middle b) (U.pending b) (U.long b) n t)
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (C0 : Arm.Measured J.short F s.initial ξ g)
    (A : Arm.Draw b (U.middle b) (U.pending b) F p ξ)
    (margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α ξ g s.initial
      ledger.w width.a width.r v o a χ z ((A.excess:Rat)+(A.N:Rat)*A.ε)
      (((4*A.drop:Nat):Rat)+(A.N:Rat)*A.ε))
    (margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v)
    (x0 : width.before .x=f) (y0 : width.before .y=f)
    (fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
      width.ρ width.κ width.e f (width.before .z) width.r o a χ z)
    (capacity : U.middle b<(U.pending b/4+1)*ledger.r)
    (E : CPanel.LaunchMeasured J s U.h U.l) :
    Nonempty (PaidCrops I) :=
  paid_from_c_counts_live large start clean guests J.inventory ok budget width ledger C0 A margins
    margin x0 y0 fit capacity E.frozen E.counts E.scatter E.anchor E.long E.stars E.support

theorem pack_from_c_receipt {u f o a χ z v F p α ξ g : Rat}
    (J : LaunchDeck L S (U.middle b) (U.pending b) (U.long b) n t)
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (C0 : Arm.Measured J.short F s.initial ξ g)
    (A : Arm.Draw b (U.middle b) (U.pending b) F p ξ)
    (margins : Arm.Margins b (U.middle b) (U.pending b) width.before F p α ξ g s.initial
      ledger.w width.a width.r v o a χ z ((A.excess:Rat)+(A.N:Rat)*A.ε)
      (((4*A.drop:Nat):Rat)+(A.N:Rat)*A.ε))
    (margin : Arm.Margin ledger.w s.initial ledger.l ledger.h v)
    (x0 : width.before .x=f) (y0 : width.before .y=f)
    (fit : Arm.Fit (U.middle b) (U.pending b) ledger.w s.initial ledger.l ledger.h
      width.ρ width.κ width.e f (width.before .z) width.r o a χ z)
    (capacity : U.middle b<(U.pending b/4+1)*ledger.r)
    (E : CPanel.LaunchMeasured J s U.h U.l) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := paid_from_c_receipt J large start clean guests ok budget width ledger C0 A margins margin x0 y0 fit capacity E
  exact paid.finish

end BHPT.PathCase.StageG
