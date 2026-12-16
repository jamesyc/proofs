module
public import Pivot.Local.Crossing

/-!
# Sheets at the terminal exit

Up contains the states avoiding the final exit. Down contains the
states using it. Changing the terminal label projects Up into Down;
Down is monotone under restoration of the heads to the terminal.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {k m : Nat} (P : ClockFrame k m) {w : Nat} {y t : State m}
    {f : Fin (k+1)} {x : State (k+1)}

def Up (y : State m) (x : State (k+1)) := (P.net y).Valid x ∧ x (Fin.last k) ≠ P.e
def Down (y : State m) (x : State (k+1)) := (P.net y).Valid x ∧ x (Fin.last k) = P.e

def force (x : State (k+1)) := Chain.set x (Fin.last k) P.e

theorem sheets (t : State m) (z : State (k+1)) :
    P.Up t z ∨ P.Down t z ↔ (P.net t).Valid z := by
  simp only [Up,Down,← and_or_left]
  exact and_iff_left (Classical.em _).symm

theorem apart (t : State m) (z : State (k+1)) (hu : P.Up t z) (hd : P.Down t z) : False :=
  hu.2 hd.2

include P in
theorem fst_ne_last : (0 : Fin (k+1)) ≠ Fin.last k := by
  have h := P.hk
  simp [Fin.ext_iff];omega

theorem firstDistinct (c : P.Crossing w y f) {a b : Nat}
    (ma : a ∈ P.G.labels P.root) (mb : b ∈ P.G.labels P.root)
    (eq : P.G.head P.root a = P.G.head P.root b) : a = b := by
  by_cases e : a = b
  · exact e
  have sa := c.slim _ _ _ mb ma (Ne.symm e) eq.symm
  have sb := c.slim _ _ _ ma mb e eq
  have kn := P.knot_ne
  have nj := P.left_root
  have st := P.straight_root
  obtain ⟨_,j,hj,hj'⟩ := c.jump
  have nz : j ≠ ⟨1,by have := P.hk;omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  unfold keep at sa sb
  grind

theorem endsOnly (c : P.Crossing w y f) (ht : P.rows.Valid t) :
    OnlyEnds (P.net t) P.L P.R := by
  intro i a ex
  by_cases z : i = 0
  · subst i
    exact .inl ⟨rfl,P.firstDistinct c ex.1 (P.left _).1
      (((P.headNone ht _ _).mp ex.2).trans P.left_root.symm)⟩
  by_cases last : i = Fin.last k
  · subst i
    exact .inr ⟨rfl,(P.uniqueExit c.slim ht ex).trans P.Rlast.symm⟩
  have h : (Fin.last k).val = k := rfl
  have hz : (0 : Fin (k+1)).val = 0 := rfl
  exact (P.noInternal c.simple ht ⟨i,by omega,by omega,a,ex⟩).elim

theorem upFirst (c : P.Crossing w y f) (ht : P.rows.Valid t) (hx : P.Up t x) :
    x 0 = P.L 0 := by
  have e := eitherExit _ (P.endsOnly c ht) x hx.1
  rw [P.Rlast] at e
  exact e.resolve_right hx.2

theorem upLeft (t : State m) : P.Up t P.L := ⟨valid_left _ (P.intL t),P.Lne⟩

theorem upPath (h : ∀ j, j ≤ k → H j) (c : P.Crossing w y f) (ht : P.rows.Valid t) :
    ∃ x, Hamilton (P.Up t) Flip P.L x := by
  let T := exclude (P.tail t) P.endPos P.e
  have hl : Left T P.tailL := by
    intro i
    have l := remove_first_left _ (P.intL t) i
    refine ⟨(exclude_mem _ _ _ _ _).mpr ⟨l.1,?_⟩,l.2⟩
    intro e
    rw [e]
    change P.L P.endPos.succ ≠ P.e
    rw [P.tail_last]
    exact P.Lne
  have hr : Forward T P.tailR := by
    intro i hi
    have r := rightTail _ (P.intR t) i
    refine ⟨(exclude_mem _ _ _ _ _).mpr ⟨r.1,?_⟩,r.2⟩
    intro e
    rw [e,show P.endPos.val+1=k from lastPos_spec P.hk] at hi
    omega
  obtain ⟨v,path⟩ := oneEndedA h T _ _ hl hr
  have eq : addFirst (P.L 0) P.tailL = P.L := addFirst_eta _
  refine ⟨addFirst (P.L 0) v,?_⟩
  rw [← eq,addFirst_zero]
  have hp := path.map (addFirst (P.L 0)) (U := P.Up t) (Q := Flip)
    (fun _ _ _ _ e => (addFirst_inj e).2) (fun _ _ _ _ e => rest_flip _ e)
  apply hp
  intro z
  constructor
  · intro hz
    obtain ⟨s,hs,rfl⟩ := (P.fixedIff t z).mp ⟨hz.1,P.upFirst c ht hz⟩
    have e := hz.2
    rw [← P.tail_last,addFirst_succ] at e
    exact ⟨s,(exclude_valid _ _ _ _).mpr ⟨hs,e⟩,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hv,ne⟩ := (exclude_valid _ _ _ s).mp hs
    refine ⟨((P.fixedIff t _).mpr ⟨s,hv,rfl⟩).1,?_⟩
    rw [← P.tail_last,addFirst_succ]
    exact ne

theorem forceLast (x : State (k+1)) : P.force x (Fin.last k) = P.e := Chain.set_self _ _ _

theorem forceLow (x : State (k+1)) {i : Fin (k+1)} (hi : i ≠ Fin.last k) :
    P.force x i = x i := Chain.set_other _ hi _

theorem forceAsLast (x : State (k+1)) :
    addLast (x ∘ Fin.castAdd 1) P.e = P.force x := by
  funext i
  by_cases hi : i = Fin.last k
  · subst i; rw [addLast_high,P.forceLast]
  · have h : (Fin.last k).val = k := rfl
    let j : Fin k := ⟨i.val,by omega⟩
    rw [P.forceLow _ hi]
    exact addLast_low _ _ j

theorem forceDown (hx : P.Up t x) : P.Down t (P.force x) := by
  have h := (terminal_valid (P.net t) (x ∘ Fin.castAdd 1) (x (Fin.last k))).mp
    (by rw [addLast_eta];exact hx.1)
  refine ⟨?_,P.forceLast x⟩
  rw [← P.forceAsLast,terminal_valid]
  refine ⟨h.1,(P.intE t).1,?_⟩
  rw [(P.intE t).2,Split.resolve_none]

theorem downPath (h : H k) (t : State m) :
    Hamilton (P.Down t) Flip (P.force P.L) P.R := by
  let G := P.net t
  have L := terminal_left_prefix G (P.intL t)
  have R := terminal_full G (P.intR t)
  have ne : ∀ i, (P.L ∘ Fin.castAdd 1) i ≠ (P.R ∘ Fin.castAdd 1) i := by
    intro i e
    exact left_right_ne (Nat.succ_lt_succ P.hk)
      (((P.intL t (i.castAdd 1)).2.symm.trans (congrArg (G.head (i.castAdd 1)) e)).trans
        (P.intR _ _).2)
  have path := to_full _ h L R ne
  let g := fun x : State k => addLast x P.e
  have endEq : g (P.R ∘ Fin.castAdd 1) = P.R := by
    unfold g; rw [← P.Rlast,addLast_eta]
  have lift := path.map g (U := P.Down t) (Q := Flip)
    (fun _ _ _ _ e => (addLast_inj e).1) (fun _ _ _ _ e => addLast_flip (.inl ⟨e,rfl⟩))
  rw [endEq,show g (P.L ∘ Fin.castAdd 1) = P.force P.L from P.forceAsLast _] at lift
  apply lift
  intro z
  constructor
  · rintro ⟨hz,he⟩
    have e : g (z ∘ Fin.castAdd 1) = z := by unfold g; rw [← he,addLast_eta]
    exact ⟨_,((terminal_valid G _ P.e).mp (by rw [← he,addLast_eta];exact hz)).1,e⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(terminal_valid G u _).mpr ⟨hu,(P.intE t).1,?_⟩,addLast_high _ _⟩
    rw [show G.head (Fin.last k) P.e = none from (P.intE t).2,Split.resolve_none]

theorem upForceFlip (hx : P.Up t x) : Flip x (P.force x) :=
  ⟨Fin.last k,by rw [P.forceLast]; exact hx.2,fun _ hi => (P.forceLow _ hi).symm⟩

theorem upNotFinal (c : P.Crossing w y f) (ht : P.rows.Valid t)
    (hx : P.Up t x) : ¬ Flip x P.R := by
  rintro ⟨i,_,eq⟩
  have ei : i = Fin.last k := by
    by_cases e : i = Fin.last k
    · exact e
    · exact (hx.2 ((eq _ (Ne.symm e)).trans P.Rlast)).elim
  subst i
  exact P.LR0 ((P.upFirst c ht hx).symm.trans (eq _ P.fst_ne_last))

theorem forceClique {z : State (k+1)} (eq : P.force x = P.force z) (ne : x ≠ z) :
    Flip x z := by
  have e : ∀ i, i ≠ Fin.last k → x i = z i :=
    fun i hi => (P.forceLow x hi).symm.trans ((congrFun eq i).trans (P.forceLow z hi))
  refine ⟨Fin.last k,?_,e⟩
  intro h
  apply ne
  funext i
  by_cases last : i = Fin.last k
  · subst i; exact h
  · exact e _ last

/-- A redirected head becomes the terminal vertex, which is already
an exit. Restoring several such heads is safe simultaneously. -/
theorem subDown (c : P.Crossing w y f) (hx : P.Down y x) : P.Down P.X x := by
  have safe : Escapes ((P.net P.X).parent x) (Fin.last k) :=
    .exit (by rw [Net.parent,hx.2]; exact (P.intE P.X).2)
  refine ⟨⟨hx.1.1,fun i => ?_⟩,hx.2⟩
  have h := hx.1.2 i
  induction h with
  | @exit j e =>
    rcases c.change j (x j) with eq | ⟨eq,_⟩
    · exact .exit (eq.trans e)
    · exact .step eq safe
  | @step j s e _ rec =>
    rcases c.change j (x j) with eq | ⟨eq,_⟩
    · exact .step (eq.trans e) rec
    · exact .step eq safe

end Pivot.ClockFrame

