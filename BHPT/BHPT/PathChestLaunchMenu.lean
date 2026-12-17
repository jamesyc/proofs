module
public import BHPT.PathChestLaunchMean

@[expose] public section

/-! Derive the selected E words and paid menu after the single
D repair, keeping the original names, masks, occupied sites,
and all three signed bank totals. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {S : Sweep I}
  {D : DBook I L S.remainder j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {Y : EBook I S.remainder t} {E : EBook I (D.afterGraph P) t}
  {J : FProgram (hostOrder b) g n} {V : LongRows J I}
variable {s : EScale b j q n m t} (ok : s.Permitted)
  (h : LaunchInventory S D Y V) (start : BudgetB I) (clean : Sweep.exclusive L I S.W)
  (guests : m≤2*hostOrder b)
  (anchor : ∀ a, Near (anchorTotal Y a:Rat) (t:Rat) s.γ)
  (long : ∀ a, Near (longDiag J Y.side a:Rat) ((n:Rat)/4) s.ε)
  (scatter : scatteredEnds Y s.scatter)
  {δ : Role→Rat}
  (tr : tracks L (D.afterGraph P) D.pending (afterWalls D P)
    (StageG.rate (fun _ => s.d) s.d δ) s.z)
  {price : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat}
  (old : PoolScores Y S.remainder D.roster.templates price s.w s.d s.l s.h s.ΔD)
  (read : ∀ a c (Z : List (Fin (hostOrder b))), Z.Nodup → Z.length≤2 →
    Read (menu D.roster.templates S.remainder (roleGate Y.free Y.side a c) Z) P price s.ΔD)
  (cells : QuasiCells (peelBook Y (D.paidEdges P)) s.d s.Q)

variable (clive : Live L S.remainder)

include ok h start clive guests anchor long scatter tr old read cells in
theorem select_from_D_live :
    ∃ E : EBook I (D.afterGraph P) t, ∃ M : MenuPlan E.roster.templates 8 17 s.Δ,
      E.origin=Y.origin ∧ E.side=Y.side ∧ E.free=Y.free ∧
      (∀ a,E.debit a=targetDiag D E J a) ∧ OriginalMenu E M ∧ M.τ=s.τ ∧
      (∀ x k y,(D.afterGraph P).Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
         Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
           (signedFraction E x k) s.η) := by
  let W : EBook I (D.afterGraph P) t := peelBook Y (D.paidEdges P)
  have live : Live L (D.afterGraph P) :=
    clive.inherit_sub (fun _ e => (Hall.mem_without.mp e).1)
  obtain ⟨total,parity⟩ := h.stock P start
  have tilt := projected_tilt (E:=W) (J:=J) ok total live h.sl h.sr tr anchor long
  have cost := ok.physical _ _ (tilt false).1 (tilt true).1
  have many : 3*(D.afterGraph P).edges.length+10≤s.N^s.K := by rw [total];exact ok.many
  obtain ⟨room⟩ := ok.room
  obtain ⟨E,M,o,side,free,target,orig,level,_,point⟩ :=
    select_paid_menu W P rfl read (peeled_scores Y P old) ok.n0 ok.nu ok.nv ok.d1
      (tilt false).2 (tilt true).2 (raw_from_cells W cells) ok.small ok.large ok.clip0 ok.big many
      (targetDiag D W J) (calibrated_exact W _ ok.positive) parity ok.budget ok.supply
      room ok.floor guests ok.scatter0 scatter (inventory_from_cells W cells
        (Rat.le_of_lt ok.rates.d0)) ok.slots (fun k => (cost k).1) (fun k => (cost k).2)
  refine ⟨E,M,o,side,free,?_,orig,level,point⟩
  intro a
  rw [target,targetDiag,targetDiag,side]

include ok h start clean guests anchor long scatter tr old read cells in
theorem select_from_D :
    ∃ E : EBook I (D.afterGraph P) t, ∃ M : MenuPlan E.roster.templates 8 17 s.Δ,
      E.origin=Y.origin ∧ E.side=Y.side ∧ E.free=Y.free ∧
      (∀ a,E.debit a=targetDiag D E J a) ∧ OriginalMenu E M ∧ M.τ=s.τ ∧
      (∀ x k y,(D.afterGraph P).Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
         Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
           (signedFraction E x k) s.η) :=
  select_from_D_live ok h start guests anchor long scatter tr old read cells (S.clean clean)

end BHPT.PathCase.StageG
