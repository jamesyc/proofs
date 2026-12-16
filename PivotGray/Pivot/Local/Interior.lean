module
public import Pivot.Local.Ink

/-! # Simultaneous head changes with an interior crossing -/
@[expose] public section
namespace Pivot.ClockFrame
open Line Corridor

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {z : State n} {u x : State (n+2)}

theorem useRight {x : State (n+2)} (dx : P.Down P.X x)
    (e : Flip x P.R) (same : x 0 = P.R 0) : Flip (P.slice x) P.innerR := by
  obtain ⟨i,ne,eq⟩ := e
  have nz : i ≠ 0 := by rintro rfl; exact ne same
  have nl : i ≠ Fin.last (n+1) := by rintro rfl;exact ne (dx.2.trans P.Rlast.symm)
  obtain ⟨j,rfl⟩ := P.isMiddle (Nat.pos_of_ne_zero (fun z => nz (Fin.ext z)))
    (by simp [Fin.ext_iff] at nl;omega)
  refine ⟨j,ne,?_⟩
  intro t ht
  exact eq _ (by intro h;apply ht; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h)))

theorem sameInterior {x : State (n+2)} (e : Flip x P.R)
    (diff : x 0 ≠ P.R 0) : P.slice x = P.innerR := by
  obtain ⟨i,_,eq⟩ := e
  have z : i = 0 := Classical.byContradiction fun ne => diff (eq 0 (Ne.symm ne))
  subst i
  funext j
  exact eq _ (by simp [middle,Fin.ext_iff])

/-- Every possible predecessor of the right state has one of the
terminal shapes covered by the corridor lemmas. -/
theorem terminalShape (c : P.Crossing w y f) (hn : 0 < n)
    (dx : P.Down P.X x) (e : Flip x P.R) :
    ∃ t, P.duplicates t x ∧
      ((∃ a, t = (P.innerR,a) ∧ Rail a) ∨
       ∃ v, t = (v,.P) ∧ P.Arch v ∧ P.innerR ≠ v ∧ P.Clear v) := by
  refine ⟨(P.slice x,P.ink (x 0)),⟨_,P.eligibleOf dx.1,rfl,P.pack_down dx⟩,?_⟩
  by_cases eq : x 0 = P.R 0
  · have edge := P.useRight dx e eq
    have act : P.Arch (P.slice x) :=
      (P.packLive c hn).mp (by rw [← eq,P.pack_down dx];exact dx)
    exact .inr ⟨_,Prod.ext rfl (P.inkRight.mpr eq),act,Ne.symm edge.ne,P.archNeighbour act edge⟩
  · exact .inl ⟨_,Prod.ext (P.sameInterior e eq) rfl,
      Rail.of_neP (fun e => eq (P.inkRight.mp e))⟩

theorem apertureEntry (h : H n) (c : P.Crossing w y f) (hn : 0 < n)
    {b p q : State n} (band : Band P.Arch P.Wall Flip P.innerR b p q)
    (hu : P.Up P.X u) (dx : P.Down P.X x) (ne : x ≠ P.force u) :
    Hamilton (P.Down P.X) Flip (P.force u) x := by
  have start : P.pack (P.slice u) (P.L 0) = P.force u := by
    rw [← P.upFirst c P.validX hu,P.pack_eta]
  have sub : P.Arch (P.slice u) ∨ P.Wall (P.slice u) := by
    have du := P.forceDown hu
    rw [← start] at du
    have left := (P.pack_valid _ _).mp du
    exact (P.innerPartition h c _).mpr (((first_head_eq _ _).mp left).1)
  obtain ⟨⟨z,a⟩,ht,hx⟩ := (P.duplicateCover h c hn _).mpr dx
  have diff : (P.slice u,Letter.X) ≠ (z,a) := by
    intro e
    rw [← e] at hx
    exact ne ((P.singleLeft _ _ hx).trans start)
  have path := band.entry sub ht diff
  have exp := P.duplicateExpansion c (Cell P.Arch P.Wall)
  have lifted := exp.ends path (fun e => StripAdj.symmOf Flip.symm e) Flip.symm
    (P.duplicatesLeft _) hx (.inl (P.singleLeft _))
  rw [start] at lifted
  exact lifted.congr (P.duplicateCover h c hn)

theorem apertureTerminal (h : H n) (c : P.Crossing w y f) (inside : P.InternalCross)
    {b p q : State n} (band : Band P.Arch P.Wall Flip P.innerR b p q) (endClear : P.Clear b)
    (hu : P.Up P.X u) (dx : P.Down P.X x) (e : Flip x P.R) :
    Hamilton (P.Down P.X) Flip x P.R ∧
    Hamilton (fun z => P.Down P.X z ∧ z ≠ P.force u) Flip x P.R := by
  have hn := P.inner_Pos inside
  have bad := P.obstruct c hn hu
  have rn : P.innerR ≠ P.slice u := fun h => bad (h ▸ P.rightClear)
  have bn : b ≠ P.slice u := fun h => bad (h ▸ endClear)
  have odd : OddEdge (fun z => P.Arch z ∨ P.Wall z) Flip := by
    intro paint
    obtain ⟨s,t,hs,ht,ne,edge,same⟩ := P.innerOdd inside paint
    exact ⟨s,t,(P.innerPartition h c _).mpr hs,(P.innerPartition h c _).mpr ht,ne,edge,same⟩
  obtain ⟨t,hx,choice⟩ := P.terminalShape c hn dx e
  have paths :
      Hamilton (Cell P.Arch P.Wall) (StripAdj Flip) (P.innerR,.P) t ∧
      Hamilton (Without (Cell P.Arch P.Wall) (P.slice u)) (StripAdj Flip) (P.innerR,.P) t := by
    rcases choice with ⟨a,rfl,rail⟩|⟨v,rfl,hv,ne,cv⟩
    · exact ⟨band.terminalRail rail,band.terminalRailGap rn bn (fun _ => odd) rail⟩
    · exact ⟨band.terminalP hv ne,band.terminalPGap hv ne rn bn (fun h => bad (h ▸ cv))⟩
  have rs : ∀ {a b : State n × Letter}, StripAdj Flip a b → StripAdj Flip b a :=
    fun e => StripAdj.symmOf Flip.symm e
  have full := (P.duplicateExpansion c _).ends paths.1 rs Flip.symm P.duplicatesRight
    hx (.inl P.singleRight)
  have gap := (P.duplicateExpansion c _).ends paths.2 rs Flip.symm P.duplicatesRight
    hx (.inl P.singleRight)
  exact ⟨(full.rev Flip.symm).congr (P.duplicateCover h c hn),
    (gap.rev Flip.symm).congr (P.duplicateGapCover h c hn hu)⟩

theorem interiorCorridor (h : ∀ j, j ≤ n+1 → H j) (c : P.Crossing w y f)
    (inside : P.InternalCross) : P.Pair y := by
  obtain ⟨u,path⟩ := P.upPath h c P.validX
  obtain ⟨b,p,q,band,clear⟩ := P.blueCycle (fun j hj => h j (by omega)) c inside
  have ih := h n (by omega)
  apply P.interiorPairOf h c path
  exact ⟨fun _ hx => P.apertureEntry ih c (P.inner_Pos inside) band path.ends.2 (P.subDown c hx),
    fun _ hx e => (P.apertureTerminal ih c inside band clear path.ends.2 (P.subDown c hx) e).1,
    fun _ hx e => (P.apertureTerminal ih c inside band clear path.ends.2 (P.subDown c hx) e).2⟩

theorem interiorPair {k m : Nat} (Q : ClockFrame k m) (h : ∀ j, j ≤ k → H j)
    {w : Nat} {y : State m} {f : Fin (k+1)} (c : Q.Crossing w y f)
    (inside : Q.InternalCross) : Q.Pair y := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ Q.hk).elim
  | succ k => exact Q.interiorCorridor h c inside

end Pivot.ClockFrame

namespace Pivot.Line

def EndsPairRule (n : Nat) : Prop :=
  ∀ k m, k+1+m = n → ∀ (P : ClockFrame k m) (w : Nat) (y : State m) (f : Fin (k+1)),
    P.Crossing w y f → ¬ P.InternalCross → P.Pair y

theorem oneClock_of_ends {n : Nat} (h : ∀ j, j ≤ n → H j)
    (full : ∀ j, j < n → FullClock j) (ends : EndsPairRule n) : OneClock n := by
  apply oneClock_of_crossing h full
  intro k m eq P w simple thin jump away
  subst n
  have hm := P.hm
  apply P.crossingGoal h (full _ (by omega)) simple thin jump ⟨jump.1,away⟩
  intro y f c
  by_cases interior : P.InternalCross
  · exact P.interiorPair (fun j hj => h j (by omega)) c interior
  · exact ends k m rfl P w y f c interior

end Pivot.Line

