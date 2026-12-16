module
public import Pivot.Chain.Sweep

/-!
# Common exits of the marked rows

A modified right sweep may terminate early, jump to a later vertex,
or leave for the prefix before the specified starting vertex.
The suffix from that starting vertex still reaches the true sink.
-/
@[expose] public section
namespace Pivot.Repair
open Line
noncomputable section
variable {n m : Nat} (D : Repair n m)

abbrev U := D.final ∘ Fin.castAdd 1
abbrev ordinary := addLast D.U D.a

def Swift (s i : Fin (m+1)) (a : Nat) :=
  a ∈ D.X.labels i ∧ (D.G.head (D.d.hi i) a = none ∨
    (∃ j : Fin (m+1), i.val < j.val ∧ D.G.head (D.d.hi i) a = some (D.d.hi j)) ∨
    (i.val < s.val ∧ ∃ j, D.G.head (D.d.hi i) a = some (D.d.lo j)))

theorem quick (s : Fin (m+1)) (y : State (m+1)) (p : ∀ i, D.Swift s i (y i)) :
    D.X.Valid y ∧ D.G.dest D.d y s = none := by
  have walk : ∀ d, ∀ i : Fin (m+1), m-i.val ≤ d →
      Escapes (D.X.parent y) i ∧ (s.val ≤ i.val →
        D.d.Trace (D.G.fixed D.d y) (some (D.d.hi i)) none) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rcases (p i).2 with e | ⟨j,lt,_⟩ | ⟨lt,_⟩
      · exact ⟨.exit (congrArg D.d.outside e),fun _ =>
          .next (by change D.d.Trace _ (D.G.head _ _) _; rw [e]; exact .sink)⟩
      · omega
      · omega
    | succ d ih =>
      intro i hi
      rcases (p i).2 with e | ⟨j,lt,e⟩ | ⟨lt,j,e⟩
      · exact ⟨.exit (congrArg D.d.outside e),fun _ =>
          .next (by change D.d.Trace _ (D.G.head _ _) _; rw [e]; exact .sink)⟩
      · obtain ⟨ex,t⟩ := ih j (by omega)
        refine ⟨.step ((congrArg D.d.outside e).trans (D.d.outside_hi _)) ex,?_⟩
        intro le
        apply Split.Trace.next
        change D.d.Trace _ (D.G.head _ _) _
        rw [e]
        exact t (by omega)
      · exact ⟨.exit ((congrArg D.d.outside e).trans (D.d.outside_lo _)),fun _ => by omega⟩
  exact ⟨⟨fun i => (p i).1,fun i => (walk m i (by omega)).1⟩,
    D.d.resolve_eq _ ((walk m s (by omega)).2 (Nat.le_refl _))⟩

theorem regular_step (i : Fin m) :
    D.G.head (D.d.hi (i.castAdd 1)) (D.U i) = some (D.d.hi i.succ) := by
  have step := (D.P.forward (D.d.hi (i.castAdd 1))
    (by simp only [d,interval,Fin.val_natAdd,Fin.val_castAdd]; omega)).2
  exact step.trans (by
    simp [rightHead,d,interval,Fin.ext_iff,Nat.add_assoc])

theorem ordinary_swift (s i : Fin (m+1)) : D.Swift s i (D.ordinary i) := by
  cases i using Fin.addCases with
  | left j =>
    rw [ordinary,addLast_low]
    exact ⟨(D.extRight _).1,.inr (.inl ⟨j.succ,by simp,D.regular_step _⟩)⟩
  | right j =>
    have e : j = 0 := by omega
    subst j
    change D.Swift s (Fin.last m) (D.ordinary (Fin.last m))
    rw [ordinary,addLast_high]
    exact ⟨D.extExit.1,.inl D.outer.2⟩

theorem alter_swift (s : Fin (m+1)) (i : Fin m) {a : Nat}
    (swift : D.Swift s (i.castAdd 1) a) :
    ∀ j, D.Swift s j (addLast (Chain.set D.U i a) D.a j) := by
  intro j
  cases j using Fin.addCases with
  | left t =>
    rw [addLast_low]
    by_cases e : t = i
    · subst t; rw [Chain.set_self]; exact swift
    · rw [Chain.set_other _ e]
      simpa [ordinary] using D.ordinary_swift s (t.castAdd 1)
  | right t =>
    have e : t = 0 := by omega
    subst t
    change D.Swift s (Fin.last m) (addLast _ _ (Fin.last m))
    rw [addLast_high]
    exact ⟨D.extExit.1,.inl D.outer.2⟩

theorem not_left {i : Fin n} {s : Fin (m+1)} {a : Nat}
    (arc : D.G.head (D.d.lo i) a = some (D.d.hi s)) : a ≠ D.L i := by
  intro eq
  have step := (D.P.left (D.d.lo i)).2
  change D.G.head (D.d.lo i) (D.L i) = leftHead (i.castAdd (m+1)) at step
  rw [← eq,arc,left_lo] at step
  cases e : leftHead i with
  | none => rw [e] at step; contradiction
  | some j =>
    rw [e,Option.map_some] at step
    exact D.d.disj j s (Option.some.inj step).symm

theorem not_right {i : Fin n} {s : Fin (m+1)} {a : Nat}
    (arc : D.G.head (D.d.lo i) a = some (D.d.hi s)) : a ≠ D.R i := by
  intro eq
  have low := (D.right D.final i).2
  change D.d.resolve _ (D.G.head _ _) = _ at low
  rw [← eq,arc] at low
  have hn := D.hn
  have step : D.d.resolve (D.G.fixed D.d D.final) (some (D.d.hi s)) =
      some (⟨0,by omega⟩ : Fin n) :=
    D.d.resolve_eq _ (final_trace (k := n) (m := m+1) D.G D.P.forward
      (final_closing (k := n) (m := m+1) D.G D.P.closing (by omega)) s)
  rw [step] at low
  unfold rightHead at low
  split at low
  · have := congrArg Fin.val (Option.some.inj low)
    simp at this
  · contradiction

theorem pair_via {i : Fin n} {a : Nat} {s : Fin (m+1)}
    (ma : a ∈ D.G.labels (D.d.lo i))
    (arc : D.G.head (D.d.lo i) a = some (D.d.hi s))
    (j : Fin m) {b : Nat} (ne : b ≠ D.U j) (swift : D.Swift s (j.castAdd 1) b) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  let Q := D.pier (by have := j.isLt; omega)
  let q := Chain.set D.U j b
  obtain ⟨ok,live⟩ := D.quick s (addLast q D.a) (D.alter_swift s j swift)
  have f : Flip q D.U := ⟨j,by simpa [q] using ne,fun _ h => Chain.set_other _ h _⟩
  have mark := Q.prescribed (D.h m (by omega)) ok f
  have term : D.ordinary ≠ D.final := by
    intro eq
    exact D.ab ((addLast_high _ _).symm.trans (congrFun eq (Fin.last m)))
  refine D.paired mark term (D.not_left arc) (D.not_right arc) ⟨ma,?_⟩ ⟨ma,?_⟩
  · change D.d.resolve _ (D.G.head _ _) = none
    rw [arc]; exact live
  · change D.d.resolve _ (D.G.head _ _) = none
    rw [arc]; exact (D.quick s D.ordinary (D.ordinary_swift s)).2

theorem boundary :
    D.G.head (D.d.lo D.t) (D.C D.t) = some (D.d.hi 0) := by
  have ht := lastPos_spec (n := n) (by have := D.hn; omega)
  have h := (D.P.forward (D.d.lo D.t) (by
    change D.t.val + 1 < n+m+1
    change D.t.val + 1 = n at ht
    omega)).2
  exact h.trans (right_lo_last D.t ht (by omega))

theorem via_exit (j : Fin m) {b : Nat}
    (hb : Exit D.G (D.d.hi (j.castAdd 1)) b) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  have ne : b ≠ D.U j := by
    intro e
    have g := hb.2
    rw [e,D.regular_step] at g
    contradiction
  exact D.pair_via (D.P.c_mem _) D.boundary j ne ⟨hb.1,.inl hb.2⟩

theorem via_jump (j : Fin m) (t : Fin (m+1)) (lt : j.val+1 < t.val) {b : Nat}
    (mb : b ∈ D.G.labels (D.d.hi (j.castAdd 1)))
    (hb : D.G.head (D.d.hi (j.castAdd 1)) b = some (D.d.hi t)) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  have ne : b ≠ D.U j := by
    intro e
    rw [e,D.regular_step] at hb
    have := D.d.hi_inj (Option.some.inj hb)
    subst t; simp at lt
  exact D.pair_via (D.P.c_mem _) D.boundary j ne
    ⟨mb,.inr (.inl ⟨t,by simp; omega,hb⟩)⟩

theorem via_crossing {i : Fin n} {a : Nat} {s : Fin (m+1)} (hs : 0 < s.val)
    (ma : a ∈ D.G.labels (D.d.lo i))
    (arc : D.G.head (D.d.lo i) a = some (D.d.hi s)) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  have hn := D.hn
  let j : Fin m := ⟨0,by omega⟩
  have h : D.G.head (D.d.hi (j.castAdd 1)) (D.first (j.castAdd 1)) =
      some (D.d.lo D.t) :=
    (D.P.left _).2.trans (left_hi_first (j.castAdd 1) rfl (by omega))
  exact D.pair_via ma arc j (D.P.diff _)
    ⟨(D.extLeft _).1,.inr (.inr ⟨hs,D.t,h⟩)⟩

end
end Pivot.Repair
