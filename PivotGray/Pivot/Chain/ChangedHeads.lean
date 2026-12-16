module
public import Pivot.Local.ChangedEnd
public import Pivot.Local.Partition

/-! # The common target of changed endpoint labels

Promoting both endpoints colours each interior vertex by the endpoint
its trajectory reaches. When no interior label crosses the cut, moving
the exterior row leaves these colours fixed. A redirected choice is
legal exactly when its target has the opposite colour.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {z : State n} {a b : Nat}

/-- The trajectory from the indicated position ends at the first vertex
when the two endpoints are made absorbing. -/
def RedHead (f : Fin (n+2)) (z : State n) :=
  f = 0 ∨ ∃ i : Fin n, f = P.middle i ∧ P.board.dest (removeFirst n) z i ≠ none

theorem redFirst (z : State n) : P.RedHead 0 z := .inl rfl

theorem blueLast (z : State n) : ¬ P.RedHead (Fin.last (n+1)) z := by
  rintro (eq|⟨i,eq,_⟩)
  · simp [Fin.ext_iff] at eq
  · have e := congrArg Fin.val eq
    rw [Fin.val_last,midIndex] at e
    omega

theorem redMiddle (z : State n) (i : Fin n) :
    P.RedHead (P.middle i) z ↔ P.board.dest (removeFirst n) z i ≠ none := by
  constructor
  · rintro (h|⟨j,e,h⟩)
    · simp [middle,Fin.ext_iff] at h
    · have t : i = j := Fin.ext (Nat.succ.inj (congrArg Fin.val e))
      subst j; exact h
  · exact fun h => .inr ⟨i,rfl,h⟩

theorem threeParts (j : Fin (n+2)) :
    j = 0 ∨ j = Fin.last (n+1) ∨ ∃ i, j = P.middle i := by
  by_cases first : j.val = 0
  · exact .inl (Fin.ext first)
  by_cases last : j.val = n+1
  · exact .inr (.inl (Fin.ext last))
  exact .inr (.inr (P.isMiddle (by omega) (by omega)))

theorem follows (hz : P.mids.Valid z) {i : Fin n} {j : Fin (n+2)}
    (h : (P.net P.X).head (P.middle i) (z i) = some j) :
    P.RedHead (P.middle i) z ↔ P.RedHead j z := by
  let A := removeFirst n
  let B := terminal (n+1)
  let q := P.board.fixed A z
  rw [P.redMiddle]
  change A.resolve q (some (A.hi i)) ≠ none ↔ _
  rw [A.resolve_hi q hz.2]
  change A.resolve q (B.outside ((P.net P.X).head (P.middle i) (z i))) ≠ none ↔ _
  rw [h]
  rcases P.threeParts j with rfl|rfl|⟨s,rfl⟩
  · have e : B.outside (some 0) = some (A.lo 0) := B.outside_hi 0
    rw [e,A.resolve_lo]
    exact iff_of_true (by simp) (P.redFirst _)
  · have e : B.outside (some (Fin.last (n+1))) = none := B.outside_lo 0
    rw [e,A.resolve_none]
    exact iff_of_false (fun h => h rfl) (P.blueLast _)
  · have e : B.outside (some (P.middle s)) = some (A.hi s) := B.outside_hi s.succ
    rw [e,P.redMiddle]
    rfl

theorem middleStep (c : P.Crossing w y f) (hz : P.mids.Valid z) (i : Fin n) :
    ∃ j, (P.net P.X).head (P.middle i) (z i) = some j ∧
      (P.RedHead (P.middle i) z ↔ P.RedHead j z) := by
  cases e : (P.net P.X).head (P.middle i) (z i) with
  | none => exact (P.noInternal c.simple P.validX
      ⟨P.middle i,by simp [middle],by simp [middle],_,hz.1 i,e⟩).elim
  | some j => exact ⟨j,rfl,P.follows hz e⟩

private theorem mids_step {i j : Fin n} :
    P.mids.parent z i = some j ↔
      (P.net P.X).head (P.middle i) (z i) = some (P.middle j) := by
  change (removeFirst n).outside ((terminal (n+1)).outside
    ((P.net P.X).head (P.middle i) (z i))) = some j ↔ _
  rw [Split.outside_some_iff,Split.outside_some_iff]
  rfl

private theorem trapped {α : Type} {p : α → Option α} {u : α}
    (e : Escapes p u) (S : α → Prop) (hu : S u)
    (closed : ∀ i, S i → ∃ j, p i = some j ∧ S j) : False := by
  induction e with
  | @exit i h =>
    obtain ⟨_,t,_⟩ := closed i hu
    rw [h] at t
    contradiction
  | @step i j h _ ih =>
    obtain ⟨k,t,hk⟩ := closed i hu
    have eq := Option.some.inj (t.symm.trans h)
    exact ih (eq ▸ hk)

private theorem endEscape (c : P.Crossing w y f) (hz : P.mids.Valid z)
    {p : Fin (n+2) → Option (Fin (n+2))}
    (hp : ∀ i, p (P.middle i) = (P.net P.X).head (P.middle i) (z i))
    (u : Fin (n+2)) (head : P.RedHead u z → Escapes p 0)
    (tail : ¬ P.RedHead u z → Escapes p (Fin.last (n+1))) :
    Escapes p u := by
  rcases P.threeParts u with rfl | rfl | ⟨i,rfl⟩
  · exact head (P.redFirst _)
  · exact tail (P.blueLast _)
  have h := hz.2 i
  induction h with
  | @exit i hx =>
    obtain ⟨j,e,col⟩ := P.middleStep c hz i
    apply Escapes.step ((hp i).trans e)
    rcases P.threeParts j with rfl|rfl|⟨s,rfl⟩
    · exact head (col.mpr (P.redFirst _))
    · exact tail (fun h => P.blueLast _ (col.mp h))
    · have no := (P.mids_step.mpr e).symm.trans hx
      contradiction
  | @step i j e _ ih =>
    have t := P.mids_step.mp e
    have eq := P.follows hz t
    exact .step ((hp i).trans t) (ih (fun h => head (eq.mpr h))
      (fun h => tail (fun q => h (eq.mp q))))

private theorem endData (bare : ¬ P.InternalCross) (hz : P.mids.Valid z)
    (ha : a ∈ P.G.labels P.root) (hb : b ∈ P.G.labels P.knot)
    (y : State m) :
    let x := addLast (addFirst a z) b
    let p := (P.net y).parent x
    (∀ j, x j ∈ (P.net y).labels j) ∧
    p 0 = (P.net y).head 0 a ∧
    p (Fin.last (n+1)) = (P.net y).head (Fin.last (n+1)) b ∧
    ∀ i, p (P.middle i) = (P.net P.X).head (P.middle i) (z i) := by
  let x := addLast (addFirst a z) b
  have first : x 0 = a := (addLast_low _ _ 0).trans (addFirst_zero _ _)
  have last : x (Fin.last (n+1)) = b := addLast_high _ _
  have mid : ∀ i, x (P.middle i) = z i := fun i =>
    (addLast_low _ _ i.succ).trans (addFirst_succ _ _ _)
  refine ⟨?_,congrArg ((P.net y).head 0) first,congrArg ((P.net y).head (Fin.last (n+1))) last,?_⟩
  · intro j
    change x j ∈ _
    rcases P.threeParts j with rfl|rfl|⟨i,rfl⟩
    · rw [first];exact ha
    · rw [last];exact hb
    · rw [mid];exact hz.1 i
  · intro i
    exact (congrArg ((P.net y).head _) (mid i)).trans
      (P.middleUnchanged bare i (hz.1 i) y).symm

theorem changedFirst (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (hz : P.mids.Valid z) (ha : a ∈ P.G.labels P.root)
    (ne : (P.net P.X).head 0 a ≠ (P.net y).head 0 a) :
    (P.net y).Valid (P.pack z a) ↔ ¬ P.RedHead f z := by
  let p := (P.net y).parent (P.pack z a)
  obtain ⟨mem,first,last,mid⟩ := P.endData bare hz ha P.exit.1 y
  have fp : p 0 = some f := first.trans ((c.change _ a).resolve_left ne).2
  have lp : Escapes p (Fin.last (n+1)) := .exit (last.trans (P.intE _).2)
  constructor
  · intro hx red
    apply trapped (p := p) (hx.2 0) (fun i => P.RedHead i z) (P.redFirst z)
    intro i hi
    rcases P.threeParts i with rfl | rfl | ⟨j,rfl⟩
    · exact ⟨f,fp,red⟩
    · exact (P.blueLast _ hi).elim
    · obtain ⟨t,e,col⟩ := P.middleStep c hz j
      exact ⟨t,(mid _).trans e,col.mp hi⟩
  · intro blue
    have entry : Escapes p 0 := .step fp
      (P.endEscape c hz mid f (fun h => (blue h).elim) (fun _ => lp))
    exact ⟨mem,fun u => P.endEscape c hz mid u (fun _ => entry) (fun _ => lp)⟩

theorem changedLast (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (hz : P.mids.Valid z) (ha : P.NewChoice y a) :
    (P.net y).Valid (addLast (addFirst (P.L 0) z) a) ↔ P.RedHead f z := by
  let p := (P.net y).parent (addLast (addFirst (P.L 0) z) a)
  obtain ⟨mem,first,last,mid⟩ := P.endData bare hz (P.intL y 0).1 ha.1 y
  have fp : Escapes p 0 := .exit (first.trans (P.intL y 0).2)
  have lp : p (Fin.last (n+1)) = some f := last.trans (P.newHead c ha)
  constructor
  · intro hx
    apply Classical.byContradiction
    intro blue
    apply trapped (p := p) (hx.2 (Fin.last (n+1))) (fun i => ¬ P.RedHead i z) (P.blueLast z)
    intro i hi
    rcases P.threeParts i with rfl | rfl | ⟨j,rfl⟩
    · exact (hi (P.redFirst _)).elim
    · exact ⟨f,lp,blue⟩
    · obtain ⟨t,e,col⟩ := P.middleStep c hz j
      exact ⟨t,(mid _).trans e,fun ht => hi (col.mpr ht)⟩
  · intro red
    have entry : Escapes p (Fin.last (n+1)) := .step lp
      (P.endEscape c hz mid f (fun _ => fp) (fun h => (h red).elim))
    exact ⟨mem,fun u => P.endEscape c hz mid u (fun _ => fp) (fun _ => entry)⟩

theorem noBackRight (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (ne : P.innerL ≠ P.innerR) (ha : a ≠ P.e) :
    ¬ (P.net P.X).Valid (addLast (addFirst (P.L 0) P.innerR) a) := by
  intro hx
  let u := Fin.last (n+1)
  have hn : 1 < n+1 := by
    apply Classical.byContradiction
    intro h; apply ne; funext i; have bound := i.isLt; omega
  have mem : a ∈ P.G.labels P.knot := by
    have m := hx.1 (Fin.last (n+1))
    rw [addLast_high] at m
    exact m
  let p := (P.net P.X).parent (addLast (addFirst (P.L 0) P.innerR) a)
  obtain ⟨_,_,last,mid⟩ := P.endData bare P.innerValidRight (P.intL P.X 0).1 mem P.X
  apply trapped (p := p) (hx.2 u) (fun j => j ≠ 0) (by simp [u])
  intro i hi
  rcases P.threeParts i with rfl | rfl | ⟨j,rfl⟩
  · exact (hi rfl).elim
  · cases e : (P.net P.X).head (Fin.last (n+1)) a with
    | none => exact (ha (P.uniqueExit c.slim P.validX ⟨mem,e⟩)).elim
    | some v =>
      refine ⟨v,last.trans e,?_⟩
      rintro rfl
      rcases P.projectedHead e with h|⟨j,_,eq⟩
      · exact c.noBack hn a mem h
      · rw [P.destX] at eq
        simp at eq
  · have eq := (mid j).trans (P.intR P.X (P.middle j)).2
    have lt : (P.middle j).val+1 < n+2 := by rw [midIndex];omega
    rw [rightHead,dite_eq_left lt] at eq
    exact ⟨⟨(P.middle j).val+1,lt⟩,eq,fun he => Nat.succ_ne_zero _ (congrArg Fin.val he)⟩

end Pivot.ClockFrame
