module
public import Pivot.Local.Aperture
public import Pivot.Chain.Mutual
public import Pivot.Chain.JumpBase

/-! # The first change of exterior assignment -/

@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {k m : Nat} (P : ClockFrame k m)

def Cross (i : Fin (k+1)) (a : Nat) :=
  a ∈ P.G.labels (P.D.lo i) ∧ ∃ j, P.G.head (P.D.lo i) a = some (P.D.hi j)

def InternalCross :=
  ∃ i : Fin (k+1), 0 < i.val ∧ i.val < k ∧ ∃ a, P.Cross i a

/-- The simultaneous redirection data after the equal-row and
backward-closing cases have been taken out. -/
structure Crossing (w : Nat) (y : State m) (f : Fin (k+1)) : Prop where
  simple : P.SimpleLast
  slim : P.Slim w
  jump : P.long w
  first : P.Cross 0 w
  valid : P.rows.Valid y
  below : f.val < k
  change : ∀ i a, (P.net P.X).head i a = (P.net y).head i a ∨
    ((P.net P.X).head i a = some (Fin.last k) ∧ (P.net y).head i a = some f)
  moves : ∃ i a, a ∈ P.G.labels (P.D.lo i) ∧ (P.net P.X).head i a ≠ (P.net y).head i a
  noBack : 1 < k → ∀ a ∈ P.G.labels P.knot, P.G.head P.knot a ≠ some P.root

def Pair (y : State m) :=
  Hamilton (Double (P.net P.X).Valid (P.net y).Valid) (StripAdj Flip) (P.L,false) (P.R,true)

theorem validX : P.rows.Valid P.X := valid_left _ (ext_left P.G P.left)

theorem destX (j : Fin m) : P.G.dest P.D P.X j = some (Fin.last k) := by
  apply P.D.resolve_eq
  suffices ∀ d, ∀ t : Fin m, t.val < d →
      P.D.Trace (P.G.fixed P.D P.X) (some (P.D.hi t)) (some (Fin.last k)) from
    this m j j.isLt
  intro d
  induction d with
  | zero => intro t; omega
  | succ d rec =>
    intro t ht
    apply Split.Trace.next
    change P.D.Trace _ (P.G.head (t.natAdd (k+1)) (P.l (t.natAdd (k+1)))) _
    rw [(P.left _).2]
    by_cases pos : 0 < t.val
    · rw [left_hi t pos]
      exact rec _ (by simp;omega)
    · rw [left_hi_first t (by omega) (Nat.zero_lt_succ k)]
      have eq : lastPos (k+1) (Nat.zero_lt_succ k) = Fin.last k := Fin.ext (by simp [lastPos])
      rw [eq]; exact .here _

theorem crossX {i : Fin (k+1)} {a : Nat} (c : P.Cross i a) :
    (P.net P.X).head i a = some (Fin.last k) := by
  obtain ⟨_,j,h⟩ := c
  change P.D.resolve _ (P.G.head (P.D.lo i) a) = _
  rw [h]
  exact P.destX j

theorem changedCross {i : Fin (k+1)} {a : Nat} {y : State m}
    (ma : a ∈ (P.net P.X).labels i)
    (diff : (P.net P.X).head i a ≠ (P.net y).head i a) : P.Cross i a := by
  refine ⟨ma,?_⟩
  cases e : P.G.head (P.D.lo i) a with
  | none =>
    apply False.elim
    apply diff
    simp [net,Net.interior,e]
  | some j =>
    rcases P.D.onto j with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact (diff ((P.headInside e).trans (P.headInside e).symm)).elim
    · exact ⟨t,rfl⟩

/-- The projection of the neighbouring exterior state sends every
changed head to a single earlier position. -/
theorem redirect {y : State m} (hy : P.rows.Valid y) (edge : Flip P.X y)
    (moves : ∃ i a, a ∈ P.G.labels (P.D.lo i) ∧
      (P.net P.X).head i a ≠ (P.net y).head i a) :
    ∃ f : Fin (k+1), f.val < k ∧ ∀ i a, (P.net P.X).head i a = (P.net y).head i a ∨
      ((P.net P.X).head i a = some (Fin.last k) ∧ (P.net y).head i a = some f) := by
  obtain ⟨j,all⟩ := P.G.changed_heads P.D P.validX hy edge
  obtain ⟨t,b,_,diff⟩ := moves
  have atEdit := (all t b).resolve_left diff
  have change : (P.net P.X).head t b = some (Fin.last k) := atEdit.1.trans (P.destX j)
  cases eq : P.G.dest P.D y j with
  | none =>
    have e := (P.headNone hy _ _).mp (atEdit.2.trans eq)
    exact (diff (((P.headNone P.validX _ _).mpr e).trans (atEdit.2.trans eq).symm)).elim
  | some f =>
    have ne : f ≠ Fin.last k := by
      rintro rfl
      exact diff (change.trans (atEdit.2.trans eq).symm)
    refine ⟨f,by have : (Fin.last k).val = k := rfl; omega,?_⟩
    intro i a
    rcases all i a with e|⟨hx,hy⟩
    · exact .inl e
    · exact .inr ⟨hx.trans (P.destX j),hy.trans eq⟩

variable {w : Nat} {y : State m}

theorem xTriangle (h : H k) (hw : P.long w) (cross : P.Cross 0 w) :
    OddEdge (P.net P.X).Valid Flip := by
  have hw' := P.long_usable _ hw
  have vc := (P.fixedPath h P.X).ends.2.1
  have vx : (P.net P.X).Valid P.R := by
    have z := (P.intR P.X)
    refine ⟨fun i => (z i).1,fun i => ?_⟩
    suffices ∀ d : Nat, ∀ j : Fin (k+1), k-j.val ≤ d →
        Escapes ((P.net P.X).parent P.R) j from this k i (by omega)
    intro d
    induction d with
    | zero =>
      intro j hj
      have last : j = Fin.last k := Fin.ext (by simp; omega)
      subst j; exact .exit (by simp [Net.parent,(z _).2,rightHead])
    | succ d ih =>
      intro j hj
      by_cases lt : j.val < k
      · exact .step (j := ⟨j.val+1,by omega⟩)
          (by simp [Net.parent,(z _).2,rightHead,lt]) (ih _ (by simp;omega))
      · exact .exit (by simp [Net.parent,(z _).2,rightHead,lt])
  have equal : ∀ j, j ≠ 0 → P.twinR w j = P.R j := by
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j => exact addFirst_succ _ _ _
  have vb : (P.net P.X).Valid (P.twinR w) := by
    have safe : Escapes ((P.net P.X).parent (P.twinR w)) 0 := by
      refine .step (j := Fin.last k) (by simp [Net.parent,twinR,P.crossX cross]) ?_
      have nz : Fin.last k ≠ 0 := by simp [Nat.ne_of_gt P.hk]
      exact .exit (by rw [Net.parent,equal _ nz,P.Rlast];exact (P.intE P.X).2)
    refine ⟨?_,fun i => Escapes.reroute ?_ safe (vx.2 i)⟩
    · intro j
      by_cases hj : j = 0
      · subst j; rw [twinR,addFirst_zero]; exact hw.1
      · rw [equal j hj]; exact vx.1 j
    · intro j hj; rw [Net.parent,Net.parent,equal j hj]
  have r : addFirst (P.C 0) P.tailR = P.R := by rw [← P.R0]; exact addFirst_eta _
  have bc : Flip (P.twinR w) P.center := first_flip _ hw'.2.2.1
  have br : Flip (P.twinR w) P.R := by rw [← r]; exact first_flip _ hw'.2.2.2
  have cr : Flip P.center P.R := by rw [← r]; exact first_flip _ (P.diff _)
  exact OddEdge.ofTriangle vb vc vx bc.ne cr.ne br.ne bc cr br

theorem equalRows (h : ∀ j, j ≤ k+1 → H j) (hw : P.long w) (cross : P.Cross 0 w)
    (fixed : ¬ ∃ i a, a ∈ P.G.labels (P.D.lo i) ∧
      (P.net P.X).head i a ≠ (P.net y).head i a) : P.Pair y := by
  have same : ∀ x, (P.net P.X).Valid x ↔ (P.net y).Valid x := by
    intro x
    have eq : (∀ i, x i ∈ (P.net P.X).labels i) →
        (P.net P.X).parent x = (P.net y).parent x := by
      intro mem
      exact funext (fun i => Classical.byContradiction (fun e => fixed ⟨i,_,mem i,e⟩))
    constructor
    · rintro ⟨hm,hv⟩; exact ⟨hm,eq hm ▸ hv⟩
    · rintro ⟨hm,hv⟩; exact ⟨hm,(eq hm).symm ▸ hv⟩
  apply ((P.prefixPath (h _ (by omega)) P.X).doubleCorrect Flip.symm
    (P.xTriangle (h _ (by omega)) hw cross) false true).congr
  rintro ⟨x,b⟩
  cases b <;> simp [Double,same]

theorem backwardPair (h : ∀ j, j ≤ k+1 → H j) (full : FullClock (k+1))
    (cross : P.Cross 0 w) (hk : 1 < k) {a : Nat}
    (mem : a ∈ P.G.labels P.knot) (back : P.G.head P.knot a = some P.root) :
    P.Pair y := by
  let d := Chain.set P.R (Fin.last k) a
  have old : ∀ i : Fin (k+1), i.val + 1 < k+1 → d i = P.R i :=
    fun i hi => Chain.set_other _ (fun e => by subst i; simp at hi) _
  have fw : Forward (P.net P.X) d := by
    intro i hi; rw [old i hi]; exact P.intR _ _
  have cl : ∀ t, Closing (P.net t) d := by
    intro t i hi
    have eq : i = Fin.last k := Fin.ext (by simp;omega)
    subst i
    rw [show d (Fin.last k) = a from Chain.set_self _ _ _]
    exact ⟨mem,P.headInside (i := Fin.last k) (j := 0) back⟩
  have diff : ∀ i, P.L i ≠ d i := by
    intro i
    by_cases hlt : i.val+1<k+1
    · rw [old i hlt]
      exact fun e => left_right_ne (by omega : 1 < k+1)
        (((P.intL P.X i).2.symm.trans (congrArg ((P.net P.X).head i) e)).trans (P.intR _ i).2)
    · have a0 := (cl P.X i (by omega)).2
      intro e
      rw [← e,(P.intL _ _).2] at a0
      simp [leftHead,show 0<i.val by omega,Fin.ext_iff] at a0
      omega
  have jump : HasJump (P.net P.X) := ⟨0,Fin.last k,hk,_,cross.1,P.crossX cross⟩
  have pre := full _ _ _ (by omega) (P.intL _) fw (cl _) diff ⟨Fin.last k,rfl,_,P.intE _⟩ (.inr jump)
  have post := ER _ (by have := P.hk;omega) h (P.intL y) (P.intR y) (cl y) old diff
  exact pre.doubleJoin post

/-- Reduction to rows with an actual change of heads and no usable
original closing label at the terminal coordinate. -/
theorem crossingGoal (h : ∀ j, j ≤ k+1+m → H j) (full : FullClock (k+1))
    (simple : P.SimpleLast) (slim : P.Slim w) (hw : P.long w)
    (cross : P.Cross 0 w)
    (actual : ∀ y f, P.Crossing w y f → P.Pair y) : P.Goal := by
  apply P.ofFirstPair h
  intro y hy _ edge
  have h' : ∀ j, j ≤ k+1 → H j := fun j hj => h j (by omega)
  by_cases moves : ∃ i a, a ∈ P.G.labels (P.D.lo i) ∧
      (P.net P.X).head i a ≠ (P.net y).head i a
  · obtain ⟨f,below,change⟩ := P.redirect hy edge moves
    by_cases back : ∃ a ∈ P.G.labels P.knot, P.G.head P.knot a = some P.root
    · by_cases big : 1 < k
      · obtain ⟨a,mem,e⟩ := back
        exact P.backwardPair h' full cross big mem e
      · exact actual y f ⟨simple,slim,hw,cross,hy,below,change,moves,fun z => (big z).elim⟩
    · exact actual y f ⟨simple,slim,hw,cross,hy,below,change,moves,
        fun _ a mem e => back ⟨a,mem,e⟩⟩
  · exact P.equalRows h' hw cross moves

end Pivot.ClockFrame

