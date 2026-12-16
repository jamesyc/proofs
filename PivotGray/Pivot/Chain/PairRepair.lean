module
public import Pivot.Chain.Accelerate

/-!
# Reduction to a single internal exit and boundary jumps

Choose the earlier of two internal exits when possible. Otherwise
a jump wholly within the prefix is retained in its last projection,
a jump into the proper suffix or within it permits a marked pair,
and only jumps to the first exterior vertex remain.
-/
@[expose] public section
namespace Pivot
open Line

namespace Repair
noncomputable section
variable {n m : Nat} (D : Repair n m)

theorem later_exit (i : Fin (n+m+1)) (b : Nat)
    (li : n ≤ i.val) (hi : InternalExitAt D.G i b) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  have bound := hi.2.1
  let j : Fin m := ⟨i.val - n,by omega⟩
  have e : i = D.d.hi (j.castAdd 1) := Fin.ext (by simp [j,d,interval]; omega)
  exact D.via_exit j (b := b) (e ▸ hi.2.2)

theorem final_only (simple : D.P.Distinct)
    (single : ∀ i a, InternalExitAt D.G i a → i = D.d.lo D.t)
    (i : Fin n) (b : Nat) (hb : Exit (D.net D.final) i b) :
    (i.val = 0 ∧ b = D.L i) ∨ (i = D.t ∧ b = D.e) := by
  have ex : Exit D.G (D.d.lo i) b :=
    Line.final_exit (k := n) (m := m+1) D.G D.P.forward D.P.closing hb
  by_cases z : i.val = 0
  · left
    refine ⟨z,simple _ _ _ ex.1 (D.P.left _).1 ?_⟩
    rw [ex.2, show D.P.G.head (D.d.lo i) (D.L i) = leftHead (D.d.lo i) from (D.P.left _).2]
    simp [d,interval,leftHead,z]
  have eq : i = D.t := D.d.lo_inj (single _ _ ⟨by
    change 0 < i.val; omega,by change i.val + 1 < n+m+1; omega,ex⟩)
  subst i
  exact .inr ⟨rfl,simple _ _ _ ex.1 D.inner.1 (ex.2.trans D.inner.2.symm)⟩

theorem prefix_jump (simple : D.P.Distinct)
    (single : ∀ i a, InternalExitAt D.G i a → i = D.d.lo D.t)
    {i j : Fin n} (lt : i.val + 1 < j.val) {b : Nat}
    (mb : b ∈ D.G.labels (D.d.lo i))
    (arc : D.G.head (D.d.lo i) b = some (D.d.lo j)) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  apply D.sweep
  cases n with
  | zero => omega
  | succ s =>
    let Q : Ring s :=
      ⟨D.net D.final,D.L,D.C,by omega,D.left _,
        int_forward (k := s+1) (m := m+1) D.G D.P.forward _,D.finalClose,
        fun _ => D.P.diff _⟩
    have ends : Q.TwoExits D.e := by
      intro u a ex
      rcases D.final_only simple single _ _ ex with ⟨z,eq⟩ | h
      · have e : u = 0 := Fin.ext z
        subst u; exact .inl ⟨rfl,eq⟩
      · exact .inr h
    have term : Q.LastExit D.e := by
      refine ⟨D.inner.1,?_⟩
      change D.d.resolve _ (D.G.head (D.d.lo D.t) D.e) = _
      rw [show D.G.head (D.d.lo D.t) D.e = none from D.inner.2,Split.resolve_none]
    have jump : HasJump Q.G := by
      refine ⟨i,j,lt,b,mb,?_⟩
      change D.d.resolve _ (D.G.head _ _) = _
      rw [arc,Split.resolve_lo]
    obtain ⟨_,_,_,_,p⟩ :=
      Q.markedJumpCore (fun u hu => D.h u (by omega)) term ends jump
    exact p.path

theorem remaining_jumps (simple : D.P.Distinct)
    (single : ∀ i a, InternalExitAt D.G i a → i = D.d.lo D.t)
    (failed : ¬ Hamilton D.G.Valid Flip D.P.l D.P.E)
    (i j : Fin (n+m+1)) (lt : i.val+1 < j.val)
    (b : Nat) (mb : b ∈ D.G.labels i) (arc : D.G.head i b = some j) :
    j.val = n := by
  rcases D.d.onto i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases D.d.onto j with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · exact (failed (D.prefix_jump simple single lt mb arc)).elim
  · change n + v.val = n
    by_cases first : v.val = 0
    · omega
    · exact (failed (D.via_crossing (by omega) mb arc)).elim
  · change n + a.val + 1 < v.val at lt
    omega
  · change n + a.val + 1 < n + v.val at lt
    let u : Fin m := ⟨a.val,by omega⟩
    have eq : a = u.castAdd 1 := rfl
    rw [eq] at mb arc
    exact (failed (D.via_jump u v (by simp [u]; omega) mb arc)).elim

end
end Repair

namespace Ring
variable {k : Nat} (P : Ring k)

theorem pair_later (h : ∀ j, j ≤ k+1 → H j)
    {e : Nat} (he : P.LastExit e) {t i : Fin (k+1)} {a b : Nat}
    (ex : InternalExitAt P.G t a) (ey : InternalExitAt P.G i b) (lt : t.val < i.val) :
    Hamilton P.G.Valid Flip P.l P.E := by
  have pos := ex.1
  have upper := ex.2.1
  suffices ∀ n m, n+m = k → t.val+1 = n → Hamilton P.G.Valid Flip P.l P.E from
    this (t.val+1) (k-(t.val+1)) (by omega) rfl
  intro n m size et
  subst k
  have hn : 1 < n := by omega
  have tid : t = (lastPos n (by omega)).castAdd (m+1) := Fin.ext (by simp [lastPos]; omega)
  let D : Repair n m := ⟨P,hn,a,e,tid ▸ ex.2.2,he,h⟩
  exact D.later_exit i b (by omega) ey

theorem pair_single (h : ∀ j, j ≤ k+1 → H j) (simple : P.Distinct)
    {e : Nat} (he : P.LastExit e) {t : Fin (k+1)} {a : Nat}
    (ex : InternalExitAt P.G t a)
    (single : ∀ i b, InternalExitAt P.G i b → i = t)
    (failed : ¬ Hamilton P.G.Valid Flip P.l P.E) :
    ∀ i j : Fin (k+1), i.val+1 < j.val →
      ∀ b ∈ P.G.labels i, P.G.head i b = some j → j.val = t.val+1 := by
  have pos := ex.1
  have upper := ex.2.1
  suffices ∀ n m, n+m = k → t.val+1 = n →
      ∀ i j : Fin (k+1), i.val+1 < j.val →
        ∀ b ∈ P.G.labels i, P.G.head i b = some j → j.val = n from
    this (t.val+1) (k-(t.val+1)) (by omega) rfl
  intro n m size et
  subst k
  have hn : 1 < n := by omega
  have tid : t = (lastPos n (by omega)).castAdd (m+1) := Fin.ext (by simp [lastPos]; omega)
  let D : Repair n m := ⟨P,hn,a,e,tid ▸ ex.2.2,he,h⟩
  exact D.remaining_jumps simple (fun i b hi => (single i b hi).trans tid) failed

theorem pairRepair (h : ∀ j, j ≤ k+1 → H j) (simple : P.Distinct)
    {e : Nat} (he : P.LastExit e) (internal : InternalExit P.G)
    (remaining : ∀ t a, InternalExitAt P.G t a →
      (∀ i b, InternalExitAt P.G i b → i = t) →
      (∀ i j : Fin (k+1), i.val+1 < j.val →
        ∀ b ∈ P.G.labels i, P.G.head i b = some j → j.val = t.val+1) →
      Hamilton P.G.Valid Flip P.l P.E) : Hamilton P.G.Valid Flip P.l P.E := by
  apply Classical.byContradiction
  intro failed
  obtain ⟨t,pos,upper,a,ex⟩ := internal
  have active : InternalExitAt P.G t a := ⟨pos,upper,ex⟩
  have single : ∀ i b, InternalExitAt P.G i b → i = t := by
    intro i b hi
    by_cases earlier : i.val < t.val
    · exact (failed (P.pair_later h he hi active earlier)).elim
    by_cases later : t.val < i.val
    · exact (failed (P.pair_later h he active hi later)).elim
    exact Fin.ext (by omega)
  exact failed (remaining t a active single (P.pair_single h simple he active single failed))

end Ring
end Pivot
