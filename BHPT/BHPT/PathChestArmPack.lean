module
public import BHPT.PathChestArmMenu

@[expose] public section

/-! Close the D/E payment interface on one fixed Stage-C graph.
Both random menus and every price vector are constructed below. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip NativeSplit Wire Engine

variable {c d k b n m t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I} {U : Orders c d k}
  {D : DBook I L S.remainder (U.middle b) (U.pending b)}
  {Y : EBook I S.remainder t} {J : FProgram (hostOrder b) (U.long b) n} {V : LongRows J I}
  {s : EScale b (U.middle b) (U.pending b) n m t}


structure Arm.Budget (b m j q : Nat) (initial ρ κ e ΔD : Rat) where
  w : Rat
  l : Rat
  h : Rat
  r : Nat
  P : Rat
  τ : Rat
  sample : Arm.Room (hostOrder b) m (DBook.keys j q).length (2*r) P τ ΔD
  edge : τ+e≤ρ
  slot : τ+e≤κ
  floor : (((hostOrder b)^3:Nat):Rat) ≤ P*(l^3*(w^3*initial^4))
  r0 : 1≤r

theorem paid_from_arms_live {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (bands : Arm.Bands D ledger.w s.initial ledger.l ledger.h)
    (bill : Arm.Gates D ledger.w s.initial ledger.l ledger.h width.ρ width.κ width.e)
    (spread : ∀ x y,DHall.hits D.links x y≤ledger.r)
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
  obtain ⟨menu,visible,_⟩ := Arm.buy D bands bill ledger.sample ledger.edge ledger.slot
    ledger.floor guests ledger.r0 spread
  exact paid_from_visible_live large start clean guests h ok budget menu width visible pre rows
    frozen counts scatter anchor long stars support

theorem pack_from_arms_live {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Live L S.remainder)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (bands : Arm.Bands D ledger.w s.initial ledger.l ledger.h)
    (bill : Arm.Gates D ledger.w s.initial ledger.l ledger.h width.ρ width.κ width.e)
    (spread : ∀ x y,DHall.hits D.links x y≤ledger.r)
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
  obtain ⟨paid⟩ := paid_from_arms_live large start clean guests h ok budget width ledger bands bill spread pre rows frozen counts scatter anchor long stars support
  exact paid.finish

theorem pack_from_arms {u : Rat}
    (large : U.threshold≤b) (start : BudgetB I) (clean : Sweep.exclusive L I S.W)
    (guests : m≤2*hostOrder b) (h : LaunchInventory S D Y V)
    (ok : s.Permitted) (budget : s.Accuracy (U.errors b) u (tolerance b U.K))
    (width : DWidth U s u)
    (ledger : Arm.Budget b m (U.middle b) (U.pending b) s.initial width.ρ width.κ width.e s.ΔD)
    (bands : Arm.Bands D ledger.w s.initial ledger.l ledger.h)
    (bill : Arm.Gates D ledger.w s.initial ledger.l ledger.h width.ρ width.κ width.e)
    (spread : ∀ x y,DHall.hits D.links x y≤ledger.r)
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
  pack_from_arms_live large start (S.clean clean) guests h ok budget width ledger bands bill spread pre rows frozen counts scatter anchor long stars support

end BHPT.PathCase.StageG
