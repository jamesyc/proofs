module
public import Pivot.Chain.Activity

/-!
# The neighbours of the final exterior row

In a neighbour of the all-right row, the destination sequence has
a constant initial interval followed by genuine exits. In particular
a final host cannot receive both kinds of defective request.
-/
@[expose] public section
namespace Pivot.Line
variable {k m : Nat} (G : Line (k+m)) {r : State (k+m)} {y : State m}

theorem final_dest (hr : Right G r) (j : Fin m) :
    G.dest (interval k m) (r ∘ Fin.natAdd k) j = none :=
  (interval k m).resolve_eq _ (final_trace G (fun i _ => hr i) (final_sink G hr) j)

/-- Outside the edited coordinate the final row simply follows its
successor, or exits at the last position. -/
theorem follows_final (hr : Right G r) (hy : (G.exterior (interval k m)).Valid y)
    (i : Fin m) (hi : y i = r (i.natAdd k)) :
    G.dest (interval k m) y i =
      if h : i.val+1 < m then G.dest (interval k m) y ⟨i.val+1,h⟩ else none := by
  let D := interval k m
  have ok : D.OutsideOK (G.fixed D y) := hy.2
  change D.resolve _ (some (D.hi i)) = _
  rw [D.resolve_hi _ ok]
  change D.resolve _ (G.head (i.natAdd k) (y i)) = _
  rw [hi,(hr _).2,right_hi]
  by_cases h : i.val+1 < m
  · simp only [rightHead,h,dite_true,Option.map_some]
    rfl
  · simp [rightHead,h]

theorem final_neighbour (hr : Right G r) (hy : (G.exterior (interval k m)).Valid y)
    (change : Flip y (r ∘ Fin.natAdd k)) :
    ∃ j : Fin m, ∀ i : Fin m, G.dest (interval k m) y i =
      if i.val ≤ j.val then G.dest (interval k m) y j else none := by
  obtain ⟨j,_,eq⟩ := change
  refine ⟨j,?_⟩
  suffices ∀ d, ∀ i : Fin m, m - i.val ≤ d → G.dest (interval k m) y i =
      if i.val ≤ j.val then G.dest (interval k m) y j else none from
    fun i => this m i (by omega)
  intro d
  induction d with
  | zero => intro i; omega
  | succ d ih =>
    intro i hi
    by_cases e : i = j
    · simp [e]
    rw [follows_final G hr hy i (eq i e)]
    by_cases h : i.val + 1 < m
    · rw [dite_eq_left h,ih _ (by simp; omega)]
      simp only [show i.val + 1 ≤ j.val ↔ i.val ≤ j.val by omega]
    · rw [dite_eq_right h,ite_eq_right (by omega)]

/-- At the final row, a surviving first-coordinate defect label must
enter above every terminal label that ceases to be active. Such a
first-coordinate label cannot be deactivated in a second neighbour
while one of those terminal labels remains active. -/
theorem final_exclusive (hr : Right G r) {x : State m}
    (hx : (G.exterior (interval k m)).Valid x)
    (hy : (G.exterior (interval k m)).Valid y)
    (cx : Flip x (r ∘ Fin.natAdd k)) (cy : Flip y (r ∘ Fin.natAdd k))
    {d e : Fin m}
    (ax : G.dest (interval k m) x d = none)
    (fx : G.dest (interval k m) x e ≠ none)
    (ay' : G.dest (interval k m) y d ≠ none)
    (fy : G.dest (interval k m) y e = none) : False := by
  obtain ⟨j,X⟩ := final_neighbour G hr hx cx
  obtain ⟨t,Y⟩ := final_neighbour G hr hy cy
  rw [X d] at ax
  rw [X e] at fx
  rw [Y d] at ay'
  rw [Y e] at fy
  split at fx <;> split at ax <;> split at ay' <;> split at fy <;>
    first | contradiction | omega

end Pivot.Line
