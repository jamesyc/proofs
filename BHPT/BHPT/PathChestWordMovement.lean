module
public import BHPT.PathChestWordPrices

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat}

theorem Variation.shift {f d : Literal b j → Rat} {cost : Rat}
    (v : Variation f d cost) (z : 0 ≤ cost) (hb : 0 < b)
    (w : List (Literal b j)) :
    Near (predict f w) (predict d w) (w.length*cost) := by
  induction w with
  | nil => exact Near.refl (b:Rat) |>.grow (by simp)
  | cons x w ih =>
    have s := predict_unit v.into_unit w
    have p := (ih.scale (v.from_unit x).1).combine
      (bound_small_product (v.step x) (Rat.natCast_pos.mpr hb) z s.1 s.2)
    apply p.grow
    have u := rt (v.from_unit x).2 (Rat.mul_nonneg (Rat.natCast_nonneg (a:=w.length)) z)
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    grind only

/-- Use the realized Stage F edge payments, rather than a uniform
absolute allowance, when the receiving test has separate upper and
lower budgets. No probability law is needed after selecting the routes. -/
def wordDebit (q : J.FReceipt G L S M) (w : List (Literal b j)) : Nat :=
  (w.map (FStock.literalDebit (L:=L)
    (FRoute.usage (q.complete.paid.map (FProgram.Entry.route J))))).sum

theorem move_scan_signed (q : J.FReceipt G L S M) (s : UnitRates L G p g)
    (h : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) (hb : 0 < b) (w : List (Literal b j)) {z : Rat}
    (u : Near (beforeCount L G S M w) (predict (sourcePrice L G δ) w) z) :
    let e := z + w.length * room g
    (q.terminal.fullCount w : Rat) ≤ predict (targetPrice p δ) w + e ∧
      predict (targetPrice p δ) w ≤ (q.terminal.fullCount w : Rat) + e + wordDebit q w := by
  let U := q.complete.paid.map (FProgram.Entry.route J)
  have stock : G.edges.Perm (q.terminal.residual.edges++FRoute.usage U) := by
    rw [q.actual]
    exact q.complete.physical
  have paid := q.terminal.preserve_routes_exact G U stock w
  have up := Rat.natCast_le_natCast.mpr paid.1
  have down := Rat.natCast_le_natCast.mpr paid.2
  rw [Rat.natCast_add] at down
  change (q.terminal.sourceCount G w : Rat) ≤ _ + (wordDebit q w:Rat) at down
  rw [actual_before q] at u
  have pre := u.combine ((unit_variation (j:=j) s h).shift (room0 _) hb w)
  have pu := pre.up
  have pd := pre.down
  dsimp only
  constructor <;> grind only

def damagedBudget (g : Nat) (z : Rat) := 600*((g:Rat)+1)+z

theorem move_scan (q : J.FReceipt G L S M) (s : UnitRates L G p g)
    (h : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) (hb : 0 < b) (w : List (Literal b j))
    (size : w.length ≤ 8) {z : Rat}
    (u : Near (beforeCount L G S M w) (predict (sourcePrice L G δ) w) z) :
    Near (q.terminal.fullCount w) (predict (targetPrice p δ) w) (damagedBudget g z) := by
  let U := q.complete.paid.map (FProgram.Entry.route J)
  have stock : G.edges.Perm (q.terminal.residual.edges++FRoute.usage U) := by
    rw [q.actual]
    exact q.complete.physical
  have p₀ := (unit_variation (j:=j) s h).shift (room0 _) hb w
  rw [actual_before q] at u
  refine q.terminal.calibrated_word G U q.complete.noGuestReuse stock w _ _ _ _ _ u p₀ ?_
  have l := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_ofNat] at l
  have d := rt l (Rat.natCast_nonneg (a:=g))
  have e := Rat.natCast_nonneg (a:=g)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,room,damagedBudget]
  grind only

end BHPT.PathCase.StageG
