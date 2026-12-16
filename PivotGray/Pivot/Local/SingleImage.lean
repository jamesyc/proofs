module
public import Pivot.Local.Sheets
public import Pivot.Chain.Reset

/-! # When all second-row states avoiding the terminal exit project to one state

Consider the first move in a listing of Up over X. It must still be
valid over Y: its new label cannot point forward into the unaltered
left steps. If it changes the terminal choice, that choice is a strict
backward jump and the penultimate right step now supplies a second image.
-/
@[expose] public section
namespace Pivot

namespace Line
variable {n : Nat}

theorem leftward (G : Line n) {l x : State n} (hl : Left G l) (hx : G.Valid x)
    {i t : Fin n} (suffix : ∀ j : Fin n, i.val < j.val → x j = l j)
    (e : G.head i (x i) = some t) : t.val < i.val := by
  apply Classical.byContradiction
  intro no
  suffices ∀ j, Escapes (G.parent x) j → i.val ≤ j.val → False from
    this i (hx.2 i) (Nat.le_refl _)
  intro j hj
  induction hj with
  | @exit j eq =>
    intro le
    change G.head j (x j) = none at eq
    by_cases ji : j = i
    · subst j; rw [e] at eq; contradiction
    · rw [suffix _ (by omega),(hl j).2] at eq
      simp [leftHead,show 0<j.val by omega] at eq
  | @step j v eq _ rec =>
    intro le
    change G.head j (x j) = some v at eq
    apply rec
    by_cases ji : j = i
    · subst j
      have vt : v = t := Option.some.inj (eq.symm.trans e)
      omega
    · rw [suffix _ (by omega),(hl j).2] at eq
      simp [leftHead,show 0<j.val by omega,Fin.ext_iff] at eq
      omega
end Line

open Line
namespace ClockFrame
variable {k m : Nat} (P : ClockFrame k m) {w : Nat} {y : State m}
    {f : Fin (k+1)} {x : State (k+1)}

theorem leftTransfer (c : P.Crossing w y f) (hx : P.Up P.X x)
    (edge : Flip P.L x) : P.Up y x := by
  obtain ⟨i,_,eq⟩ := edge
  have same : (P.net P.X).parent x = (P.net y).parent x := by
    funext j
    by_cases ji : j = i
    · subst j
      rcases c.change i (x i) with yes|⟨bad,_⟩
      · exact yes
      · have lt := leftward _ (P.intL P.X) hx.1
          (fun j hj => (eq j (by omega)).symm) bad
        simp at lt;omega
    · change (P.net P.X).head j (x j) = (P.net y).head j (x j)
      rw [← eq j ji,(P.intL _ _).2,(P.intL _ _).2]
  refine ⟨⟨hx.1.1,?_⟩,hx.2⟩
  rw [← same]
  exact hx.1.2

theorem upBack (c : P.Crossing w y f) (hx : P.Up P.X x) :
    ∃ s : Fin (k+1), s.val < k ∧
      P.G.head P.knot (x (Fin.last k)) = some (P.D.lo s) := by
  cases e : (P.net P.X).head (Fin.last k) (x (Fin.last k)) with
  | none => exact (hx.2 (P.uniqueExit c.slim P.validX ⟨hx.1.1 _,e⟩)).elim
  | some s =>
    have ne : s ≠ Fin.last k := by
      rintro rfl
      exact cannot_loop _ hx.1 _ e
    refine ⟨s,by have : (Fin.last k).val = k := rfl; omega,?_⟩
    rcases P.projectedHead e with eq|⟨j,_,he⟩
    · exact eq
    · exact (ne (Option.some.inj (he.symm.trans (P.destX j)))).elim

theorem strictBack (c : P.Crossing w y f) (hx : P.Up P.X x)
    (ne : x (Fin.last k) ≠ P.L (Fin.last k)) :
    ∃ s : Fin (k+1), s.val+1 < k ∧
      P.G.head P.knot (x (Fin.last k)) = some (P.D.lo s) := by
  obtain ⟨s,lt,head⟩ := P.upBack c hx
  by_cases short : s.val+1=k
  · apply False.elim
    apply ne
    apply P.noAlias c.slim P.knot_ne (hx.1.1 _) (P.left P.knot).1
    rw [head,(P.left _).2]
    have h := P.hk
    simp [leftHead,h,Fin.ext_iff,knot,D]
    omega
  · exact ⟨s,by omega,head⟩

theorem secondImage (c : P.Crossing w y f) (hx : P.Up P.X x)
    (hy : P.Up y x) (edge : Flip P.L x) (eq : P.force x = P.force P.L) :
    ∃ z, P.Up y z ∧ P.force z ≠ P.force P.L := by
  have early : ∀ j, j ≠ Fin.last k → x j = P.L j :=
    fun j hj => (P.forceLow _ hj).symm.trans ((congrFun eq j).trans (P.forceLow _ hj))
  have ne : x (Fin.last k) ≠ P.L (Fin.last k) := by
    intro e
    apply edge.ne
    funext i
    by_cases last : i = Fin.last k
    · subst i; exact e.symm
    · exact (early _ last).symm
  obtain ⟨s,lt,head⟩ := P.strictBack c hx ne
  let j : Fin (k+1) := ⟨k-1,by omega⟩
  let z := Chain.set x j (P.R j)
  have jh : j.val+1=k := by simp [j];omega
  have jl : j ≠ Fin.last k := by simp [Fin.ext_iff,j];omega
  have agree : ∀ t, t ≠ j → z t = x t := fun _ ht => Chain.set_other _ ht _
  have safe : Escapes ((P.net y).parent z) j := by
    have step : (P.net y).head j (P.R j) = some (Fin.last k) := by
      rw [(P.intR _ _).2]
      simp [rightHead,jh];rfl
    have h : (P.net y).head (Fin.last k) (x (Fin.last k)) = some s :=
      P.headInside (i := Fin.last k) head
    refine .step (j := Fin.last k) (by rw [Net.parent,show z j = P.R j from Chain.set_self _ _ _]; exact step)
      (.step (j := s) (by rw [Net.parent,agree _ (Ne.symm jl)]; exact h) ?_)
    apply partial_left _ (P.intL y) (d := j.val) _ s (by omega)
    intro i hi
    have il : i ≠ Fin.last k := by simp [Fin.ext_iff];omega
    exact (agree i (by omega)).trans (early _ il)
  refine ⟨z,⟨⟨?_,fun i => Escapes.reroute ?_ safe (hy.1.2 i)⟩,?_⟩,?_⟩
  · intro t
    by_cases tj : t = j
    · subst t; rw [show z j = P.R j from Chain.set_self _ _ _]; exact (P.intR y j).1
    · rw [agree _ tj]; exact hy.1.1 t
  · intro t ht;rw [Net.parent,Net.parent,agree _ ht]
  · rw [agree _ (Ne.symm jl)]
    exact hx.2
  · intro e
    have val := congrFun e j
    rw [P.forceLow _ jl,P.forceLow _ jl,show z j = P.R j from Chain.set_self _ _ _] at val
    exact left_right_ne (Nat.succ_lt_succ P.hk)
      (((P.intL y j).2.symm.trans (congrArg ((P.net y).head j) val.symm)).trans (P.intR _ _).2)

theorem singleUp (c : P.Crossing w y f) {u : State (k+1)} (path : Hamilton (P.Up P.X) Flip P.L u)
    (single : ∀ x, P.Up y x → P.force x = P.force P.L) : ∀ x, P.Up P.X x → x = P.L := by
  by_cases eq : P.L = u
  · subst u; exact path.sole
  obtain ⟨x,edge,tail⟩ := path.uncons eq
  have hx := tail.ends.1.1
  have hy := P.leftTransfer c hx edge
  obtain ⟨z,hz,ne⟩ := P.secondImage c hx hy edge (single _ hy)
  exact (ne (single z hz)).elim

/-- A corridor statement with the three embedded endpoints made explicit. -/
structure Connectors (y : State m) (u : State (k+1)) : Prop where
  flexible : ∀ x, P.Down y x → x ≠ P.force u →
    Hamilton (P.Down P.X) Flip (P.force u) x
  full : ∀ x, P.Down y x → Flip x P.R → Hamilton (P.Down P.X) Flip x P.R
  gap : ∀ x, P.Down y x → Flip x P.R →
    Hamilton (fun z => P.Down P.X z ∧ z ≠ P.force u) Flip x P.R

theorem interiorPairOf (h : ∀ j, j ≤ k → H j) (c : P.Crossing w y f)
    {u : State (k+1)} (path : Hamilton (P.Up P.X) Flip P.L u)
    (g : P.Connectors y u) : P.Pair y := by
  have a : Aperture (P.Up P.X) (P.Down P.X) (P.Up y) (P.Down y) Flip P.L P.R u P.force :=
    ⟨Flip.symm,path,P.upPath h c c.valid,P.downPath (h _ (Nat.le_refl _)) y,
      P.apart P.X,P.apart y,P.forceDown path.ends.2,P.upForceFlip path.ends.2,
      fun _ hx => ⟨P.forceDown hx,P.upForceFlip hx⟩,fun _ _ => P.forceClique,
      fun _ hx => P.upNotFinal c c.valid hx,P.singleUp c path,g.flexible,g.full,g.gap⟩
  apply a.solve.congr
  rintro ⟨z,d⟩
  cases d <;> simp [Double,P.sheets]

end ClockFrame
end Pivot

