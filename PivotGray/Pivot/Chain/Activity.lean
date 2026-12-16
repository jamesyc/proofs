module
public import Pivot.Chain.Redirect
public import Pivot.Chain.Interval
public import Pivot.Chain.Reverse

/-!
# Active labels

An exterior coordinate is active if its trajectory reaches the original
sink. Redirecting all promoted-root exits to this coordinate exhibits a
Hamilton ordering of just the active rows. This is an auxiliary order;
the main row order is not changed.
-/
@[expose] public section
namespace Pivot
namespace Split
variable {A B V : Type} (D : Split A B V) {q p : B → Option V}

/-- Across one exterior edit, the only destinations which change are the
two destinations of the edited coordinate itself. -/
theorem change (hq : D.OutsideOK q) (hp : D.OutsideOK p) (j : B)
    (eq : ∀ i, i ≠ j → q i = p i) (v : Option V) :
    D.resolve q v = D.resolve p v ∨
    (D.resolve q v = D.resolve q (some (D.hi j)) ∧
     D.resolve p v = D.resolve p (some (D.hi j))) := by
  suffices ∀ u z, D.Trace q u z → D.resolve q u = D.resolve p u ∨
      (D.resolve q u = D.resolve q (some (D.hi j)) ∧
       D.resolve p u = D.resolve p (some (D.hi j))) from
    this v _ (D.trace_resolve q hq v)
  intro u z h
  induction h with
  | sink => exact .inl (by simp)
  | here => exact .inl (by simp)
  | @next i z _ ih =>
    by_cases e : i = j
    · subst i; exact .inr ⟨rfl,rfl⟩
    · rw [D.resolve_hi q hq i,D.resolve_hi p hp i,← eq i e]
      exact ih

/-- A promoted vertex without any incoming exterior label can never be
the destination of an exterior trajectory. -/
theorem avoids (hq : D.OutsideOK q) {a : A} (no : ∀ j, q j ≠ some (D.lo a)) (j : B) :
    D.resolve q (some (D.hi j)) ≠ some a := by
  have aux : ∀ u z, D.Trace q u z → z = some a → u = some (D.lo a) := by
    intro u z h
    induction h with
    | sink => intro; contradiction
    | here i =>
      intro eq
      rw [Option.some.inj eq]
    | @next i z _ ih =>
      intro eq
      exact (no i (ih eq)).elim
  intro he
  exact D.disj a j (Option.some.inj (aux _ _ (D.trace_resolve q hq _) he)).symm

end Split

namespace Net
variable {A B V : Type} (G : Net V) (D : Split A B V)

noncomputable def dest (y : B → Nat) (d : B) : Option A :=
  D.resolve (G.fixed D y) (some (D.hi d))

def Active (d : B) (y : B → Nat) : Prop :=
  (G.exterior D).Valid y ∧ G.dest D y d = none

theorem active_iff (d : B) (y : B → Nat) :
    (G.redirect D d (fun z => z = none)).Valid y ↔ G.Active D d y :=
  G.redirect_valid D d _ y

theorem changed_heads {x y : B → Nat}
    (hx : (G.exterior D).Valid x) (hy : (G.exterior D).Valid y) (hxy : Flip x y) :
    ∃ j, ∀ i a,
      (G.interior D x).head i a = (G.interior D y).head i a ∨
      ((G.interior D x).head i a = G.dest D x j ∧
       (G.interior D y).head i a = G.dest D y j) := by
  obtain ⟨j,_,eq⟩ := hxy
  refine ⟨j,fun i a => D.change (q := G.fixed D x) (p := G.fixed D y)
    hx.2 hy.2 j ?_ (G.head (D.lo i) a)⟩
  intro t ht
  simp only [fixed,eq t ht]

theorem active_exit {x : B → Nat} (hx : (G.exterior D).Valid x) {d : B} {i : A} {a : Nat}
    (he : G.head (D.lo i) a = some (D.hi d)) :
    (G.interior D x).head i a = none ↔ G.Active D d x := by
  change D.resolve _ (G.head _ _) = none ↔ _
  rw [he]
  exact (and_iff_right hx).symm

end Net

namespace Line
variable {k m : Nat} (G : Line (k+m)) {l r : State (k+m)}

/-- The auxiliary order for a label entering the exterior at d starts
with the pure-right exterior row. -/
theorem active_order (h : A m) (hl : Left G l) (hr : Right G r) (d : Fin m) :
    ∃ w, Hamilton (G.Active (interval k m) d) Flip (r ∘ Fin.natAdd k) w := by
  let D := interval k m
  let F := G.redirect D d (fun z => z = none)
  have L : Backward F (l ∘ Fin.natAdd k) := by
    intro j hj
    refine ⟨(hl _).1,?_⟩
    have hj' : G.head (D.hi j) (l (D.hi j)) =
        some (D.hi (⟨j.val-1, by omega⟩ : Fin m)) :=
      (hl _).2.trans (left_hi j hj)
    exact (G.redirect_hi D d _ hj').trans (by simp [leftHead,hj])
  have R : Right F (r ∘ Fin.natAdd k) := by
    intro j
    refine ⟨(hr _).1,?_⟩
    change D.retarget d (fun z => z = none)
      (G.head (j.natAdd k) (r (j.natAdd k))) = _
    rw [(hr _).2,right_hi]
    cases rightHead j with
    | none => simp [Split.gate]
    | some t => exact D.retarget_hi d _ t
  obtain ⟨w,hw⟩ := reverseA F h L R
  exact ⟨w,hw.congr (G.active_iff D d)⟩

end Line
end Pivot
