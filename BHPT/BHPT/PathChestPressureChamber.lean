module
public import BHPT.PathChestPressureTallies

@[expose] public section

/-! Pointwise comparison with optional diagonal/crossing-specific
error budgets. The estimates below precede MenuPlan: they can supply
the physical slack needed to construct it. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine

variable {v : Nat} {w d l h : Rat}

def bankTag (s : Fin v→Bool) (e : Edge v) : Option Bool :=
  if s e.low=s e.high then some (s e.low) else none

/-- Absolute bounds on three finite, unweighted tallies. The signed
extra-neighbour count is compared to zero. -/
structure CountWindow where
  pin : Rat
  core : Rat
  pinErr : Rat
  coreErr : Rat
  driftErr : Rat

def CountWindow.lower (q : CountWindow) (w d l h : Rat) :=
  pricedCounts w d l h (q.pin-q.pinErr) (q.core-q.coreErr) (-q.driftErr)

def CountWindow.upper (q : CountWindow) (w d l h : Rat) :=
  pricedCounts w d h l (q.pin+q.pinErr) (q.core+q.coreErr) q.driftErr

def CountWindow.width (q : CountWindow) (w d l h : Rat) :=
  q.upper w d l h - q.lower w d l h

theorem lock_price_pos (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h)
    (n r : Nat) : 0<lockPrice w d l h n r :=
  Rat.mul_pos (Rat.pow_pos l0) (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.pow_pos h0) (Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0))))

theorem counts_mono (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h)
    {a b c x y z : Rat} (u : a≤x) (v : b≤y) (k : c≤z) :
    pricedCounts w d l h a b c ≤ pricedCounts w d l h x y z := by
  have p := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (lock_price_pos w0 d0 l0 h0 1 1))
  have q := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt (lock_price_pos w0 d0 l0 h0 2 1))
  have r := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt (lock_price_pos w0 d0 l0 h0 2 2))
  unfold pricedCounts weightedTriple
  grind only

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

structure CountTests (d : Rat) (q : Option Bool → CountWindow) : Prop where
  pins : ∀ e∈G.edges, Near (pinTotal E e) (q (bankTag E.side e)).pin (q (bankTag E.side e)).pinErr
  cores : ∀ e∈G.edges, Near (coreTotal E e) (q (bankTag E.side e)).core (q (bankTag E.side e)).coreErr
  drift : ∀ e∈G.edges, Near (neighborDrift E d e) 0 (q (bankTag E.side e)).driftErr

structure PressureInput (w d l h : Rat) (q : Option Bool→CountWindow) : Prop where
  w0 : 0<w
  d0 : 0<d
  l0 : 0<l
  h0 : 0<h
  pools : ∀ a,PoolWindow (E.roster.job a) w d l h
  counts : CountTests E d q

variable {q : Option Bool→CountWindow}

theorem real_chamber (H : PressureInput E w d l h q)
    (e : Edge (hostOrder b)) (he : e∈G.edges) :
    (q (bankTag E.side e)).lower w d l h ≤ realLoad E e ∧
    realLoad E e ≤ (q (bankTag E.side e)).upper w d l h := by
  have p := H.counts.pins e he
  have c := H.counts.cores e he
  have z := H.counts.drift e he
  obtain ⟨a,b⟩ := price_on_counts E H.w0 H.d0 H.l0 H.h0 H.pools e he
  have low {x y r : Rat} (g : Near x y r) : y-r≤x := by have := g.down; grind only
  have lz := low z
  have uz := z.up
  rw [Rat.zero_add] at uz
  rw [Rat.sub_eq_add_neg,Rat.zero_add] at lz
  exact ⟨Rat.le_trans (counts_mono H.w0 H.d0 H.l0 H.h0 (low p) (low c) lz) a,
      Rat.le_trans b (counts_mono H.w0 H.d0 H.h0 H.l0 p.up c.up uz)⟩

theorem real_unused (e : Edge (hostOrder b)) (he : e∉G.edges) : realLoad E e=0 := by
  rw [realLoad,PieceRoster.load_total,PieceRoster.total_jobs]
  have z (a : Fin t) (R : AtomRealization (E.roster.templates a)) :
      indicator (uses (physicalToken t e) (⟨a,R⟩ : AtomChoice E.roster.templates))=0 := by
    have no : e∉R.edges := fun m => he (((E.roster.job a).run R).edges_sub
      ((Piece.run_edges _ _).symm ▸ m))
    simp [indicator,uses,R.exact_physical,no]
  simp only [z,PieceRoster.average_zero,rat_sum_const,Rat.mul_zero]

/-- A physical cap on *every* token, in the input form needed by
PieceRoster.load_from_prices. No vacancy/stock cap is assumed. -/
theorem physical_price_cap (H : PressureInput E w d l h q) {τ : Rat}
    (hi : τ≤1) (cap : ∀ k,(q k).upper w d l h≤1-τ) :
    ∀ e, E.roster.edgePrice (six_free E) e≤1-τ := by
  intro e
  have inc : ∀ a,(E.roster.templates a).freeIncident := by
    intro a
    change ∀ e∈(lineGraph 6).edges, e.low.val<6 ∨ e.high.val<6
    decide
  rw [←PieceRoster.edge_price_exact _ _ inc]
  change realLoad E e≤1-τ
  by_cases he : e∈G.edges
  · exact Rat.le_trans (real_chamber E H e he).2 (cap _)
  · rw [real_unused E e he]; grind only

end BHPT.PathCase.StageG
