module
public import Pivot.Local.BareArch

/-!
# The first pair with fixed first heads

Above the two exterior states the full prefix is the disjoint union
of a common layer and, in the second projection, a set of choices at
the terminal vertex which were previously loops.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {x : State (n+2)} {a : Nat}

def Calm (y : State m) := ¬ ∃ a ∈ P.G.labels P.root,
  (P.net P.X).head 0 a ≠ (P.net y).head 0 a

def NewChoice (y : State m) (a : Nat) :=
  a ∈ P.G.labels P.knot ∧
    (P.net P.X).head (Fin.last (n+1)) a ≠ (P.net y).head (Fin.last (n+1)) a

def Switch (y : State m) (x : State (n+2)) :=
  (P.net y).Valid x ∧ P.NewChoice y (x (Fin.last (n+1)))

theorem fixedEarly (bare : ¬ P.InternalCross) (calm : P.Calm y)
    (i : Fin (n+2)) (lt : i.val < n+1) (mem : a ∈ (P.net P.X).labels i) :
    (P.net P.X).head i a = (P.net y).head i a := by
  by_cases z : i = 0
  · subst i; exact Classical.byContradiction (fun ne => calm ⟨a,mem,ne⟩)
  · have eq : (0 : Fin (n+2)).val = 0 := rfl
    obtain ⟨j,rfl⟩ := P.isMiddle (by omega) lt
    exact P.middleUnchanged bare j mem _

theorem hasChoice (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (calm : P.Calm y) : ∃ a, P.NewChoice y a := by
  obtain ⟨i,a,mem,ne⟩ := c.moves
  by_cases last : i = Fin.last (n+1)
  · subst i;exact ⟨a,mem,ne⟩
  · have eq : (Fin.last (n+1)).val = n+1 := rfl
    exact (ne (P.fixedEarly bare calm i (by omega) mem)).elim

theorem newHead (c : P.Crossing w y f) (ha : P.NewChoice y a) :
    (P.net y).head (Fin.last (n+1)) a = some f :=
  ((c.change _ a).resolve_left ha.2).2

theorem noLoop (c : P.Crossing w y f) (hx : (P.net P.X).Valid x) :
    ¬ P.NewChoice y (x (Fin.last (n+1))) :=
  fun ch => cannot_loop _ hx _ ((c.change _ _).resolve_left ch.2).1

theorem commonValid (bare : ¬ P.InternalCross) (calm : P.Calm y)
    (ns : ¬ P.NewChoice y (x (Fin.last (n+1)))) :
    (P.net P.X).Valid x ↔ (P.net y).Valid x := by
  have eq : (∀ i, x i ∈ (P.net P.X).labels i) →
      (P.net P.X).parent x = (P.net y).parent x := by
    intro mem
    funext i
    by_cases last : i = Fin.last (n+1)
    · subst i
      exact Classical.byContradiction (fun ne => ns ⟨mem _,ne⟩)
    · have e : (Fin.last (n+1)).val = n+1 := rfl
      exact P.fixedEarly bare calm i (by omega) (mem i)
  constructor
  · intro h; exact ⟨h.1,by rw [← eq h.1];exact h.2⟩
  · intro h; exact ⟨h.1,by rw [eq h.1];exact h.2⟩

theorem switchCover (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (calm : P.Calm y) (x : State (n+2)) :
    (P.net P.X).Valid x ∨ P.Switch y x ↔ (P.net y).Valid x := by
  constructor
  · rintro (hx|hx)
    · exact (P.commonValid bare calm (P.noLoop c hx)).mp hx
    · exact hx.1
  · intro hx
    by_cases ns : P.NewChoice y (x (Fin.last (n+1)))
    · exact .inr ⟨hx,ns⟩
    · exact .inl ((P.commonValid bare calm ns).mpr hx)

theorem switchUp (hx : P.Switch y x) : P.Up y x := by
  refine ⟨hx.1,fun e => hx.2.2 ?_⟩
  rw [e,(P.intE _).2,(P.intE _).2]

theorem switchForce (c : P.Crossing w y f) (hx : P.Switch y x) :
    P.Down P.X (P.force x) ∧ P.force x ≠ P.R ∧ P.L ≠ P.force x := by
  have hu := P.switchUp hx
  refine ⟨P.subDown c (P.forceDown hu),?_,?_⟩
  · intro e
    exact P.LR0 (((P.upFirst c c.valid hu).symm.trans
      (P.forceLow x P.fst_ne_last).symm).trans (congrFun e 0))
  · intro e
    exact P.Lne ((congrFun e _).trans (P.forceLast x))

theorem changeEnds (c : P.Crossing w y f) (hx : P.Switch y x)
    (eq : P.slice x = P.innerR) : Flip (P.force x) P.R := by
  rw [← P.pack_eta,eq,P.upFirst c c.valid (P.switchUp hx)]
  exact P.pack_right ▸ P.pack_step (x := P.innerR) (z := P.innerR)
    (.inr ⟨rfl,P.LR0⟩)

end Pivot.ClockFrame
