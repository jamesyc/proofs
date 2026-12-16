module
public import Pivot.Local.ClockReduce

/-!
# The last pair when no jump crosses the promoted prefix

The first labels agree at both required global endpoints. A fixed
first exit gives an ordinary full line on the remaining positions.
In the final row the genuine last exit and the closing label project
to the same head in this smaller line.
-/
@[expose] public section
namespace Pivot

variable {V : Type} {F G : V → Prop} {R : V → V → Prop} {L C A E : V}

/-- The order A₀,A₁,C₁, followed by the reduced first and second
rows. Only the two common states A,C are prescribed. -/
theorem endDouble
    (r₀ : F A) (r₁ : G A) (c₁ : G C) (move : R A C) (ne : A ≠ C)
    (early : Hamilton (fun z => F z ∧ z ≠ A) R C L)
    (late : Hamilton (fun z => G z ∧ z ≠ A ∧ z ≠ C) R L E) :
    Hamilton (Double F G) (StripAdj R) (A,false) (E,true) := by
  have aa := (Hamilton.singleton (A,false) (StripAdj R)).join
    (Hamilton.singleton (A,true) (StripAdj R)) (by rintro _ rfl h; simp at h)
    (.inr ⟨rfl,by simp⟩)
  have ac := aa.join (Hamilton.singleton (C,true) (StripAdj R))
    (by rintro _ (e|e) rfl <;> exact ne (congrArg Prod.fst e.symm)) (.inl ⟨move,rfl⟩)
  have pre := ac.join (early.rail false) (by
    rintro z ((rfl|rfl)|rfl) ⟨hz,t⟩
    · exact hz.2 rfl
    · contradiction
    · contradiction) (.inr ⟨rfl,by simp⟩)
  refine (pre.join (late.rail true) ?_ (.inr ⟨rfl,by simp⟩)).congr ?_
  · rintro z (((rfl|rfl)|rfl)|e) ⟨hz,t⟩
    · contradiction
    · exact hz.2.1 rfl
    · exact hz.2.2 rfl
    · exact Bool.noConfusion (e.2.symm.trans t)
  · rintro ⟨x,b⟩
    cases b <;> simp [Double] <;> grind

namespace Line
variable {k : Nat}

/-- Removing the first vertex turns a line with both end exits into
a line with both end exits on the remaining positions. -/
theorem rightTail (G : Line (k+1)) {r : State (k+1)} (hr : Right G r) :
    Right (G.exterior (removeFirst k)) (r ∘ Fin.succ) := by
  intro i
  refine ⟨(hr _).1,?_⟩
  change (removeFirst k).outside (G.head i.succ (r i.succ)) = _
  rw [(hr _).2]
  by_cases h : i.val+1 < k
  · let j : Fin k := ⟨i.val+1,h⟩
    have eq : rightHead i.succ = some j.succ := by simp [rightHead,h,j]
    rw [eq]
    exact ((removeFirst k).outside_hi j).trans (by simp [rightHead,h,j])
  · simp [rightHead,h]

/-- A valid state of a line with no forward jumps, with its only
chosen exit at the last position, points right everywhere. -/
theorem onlyRight (G : Line (k+1)) (nj : ¬ HasJump G)
    {z : State (k+1)} (hz : G.Valid z)
    (no : ∀ j, j.val < k → ¬ Exit G j (z j)) (i : Fin (k+1)) :
    G.head i (z i) = rightHead i := by
  have bound : ∀ j v, G.head j (z j) = some v → v.val ≤ j.val + 1 :=
    fun j v eq => Nat.le_of_not_lt fun lt => nj ⟨j,v,lt,z j,hz.1 _,eq⟩
  cases e : G.head i (z i) with
  | none =>
    have lt : ¬i.val < k := fun hi => no _ hi ⟨hz.1 i,e⟩
    simp [rightHead,lt]
  | some t =>
    have bd := bound i t e
    have lt : i.val < t.val := by
      apply Classical.byContradiction
      intro back
      suffices ∀ j, Escapes (G.parent z) j → j.val ≤ i.val → False from
        this i (hz.2 i) (Nat.le_refl _)
      intro j hj
      induction hj with
      | @exit j eq =>
        intro le
        by_cases ji : j = i
        · subst j
          have bad := (show G.head i (z i) = none from eq).symm.trans e
          cases bad
        · exact no _ (by omega) ⟨hz.1 j,eq⟩
      | @step j v eq _ ih =>
        intro le
        have bnd := bound j v eq
        apply ih
        by_cases ji : j = i
        · subst j
          have tv : v = t := Option.some.inj (eq.symm.trans e)
          subst v; omega
        · omega
    simp [rightHead,show i.val < k by omega,Fin.ext_iff]
    omega

end Line

open Line
namespace ClockFrame
variable {k m : Nat} (P : ClockFrame k m) {w : Nat} {y : State m}

def tailL := P.L ∘ Fin.succ
def tailR := P.R ∘ Fin.succ
def tailC := P.C ∘ Fin.succ
def center := addFirst (P.L 0) P.tailR
def endPos := lastPos k P.hk

noncomputable def tail (y : State m) := (P.net y).exterior (removeFirst k)
noncomputable def fixed (y : State m) (z : State (k+1)) :=
  (P.net y).Valid z ∧ z 0 = P.L 0

theorem L0 : P.L 0 = P.l P.root := rfl
theorem C0 : P.C 0 = P.c P.root := rfl
theorem R0 : P.R 0 = P.C 0 := by
  have hk := P.hk
  simp [R,turn,C,D,Nat.ne_of_gt hk]
theorem LR0 : P.L 0 ≠ P.R 0 := by rw [P.R0]; exact P.diff _
theorem tail_last : P.endPos.succ = Fin.last k := by
  apply Fin.ext
  exact lastPos_spec P.hk
theorem Rlast : P.R (Fin.last k) = P.e := by simp [R,turn]
theorem Cne : P.C (Fin.last k) ≠ P.e := by
  intro eq
  exact P.c_nonexit P.knot (by change P.G.head P.knot (P.C (Fin.last k)) = none
                               rw [eq]; exact P.exit.2)
theorem Lne : P.L (Fin.last k) ≠ P.e := by
  intro eq
  exact P.l_nonexit P.knot P.knot_ne (by
    change P.G.head P.knot (P.L (Fin.last k)) = none
    rw [eq]; exact P.exit.2)

theorem fixedIff (y : State m) (z : State (k+1)) :
    P.fixed y z ↔ ∃ t, (P.tail y).Valid t ∧ addFirst (P.L 0) t = z := by
  have hl : Exit (P.net y) 0 (P.L 0) := ⟨(P.intL y 0).1,(P.intL y 0).2⟩
  constructor
  · rintro ⟨hz,z0⟩
    refine ⟨z ∘ Fin.succ,?_,?_⟩
    · apply (first_valid (P.net y) hl _).mp; rw [← z0,addFirst_eta]; exact hz
    · rw [← z0,addFirst_eta]
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(first_valid _ hl _).mpr ht,addFirst_zero _ _⟩

theorem fixedPath (h : H k) (y : State m) : Hamilton (P.fixed y) Flip P.L P.center := by
  have path : Hamilton (P.tail y).Valid Flip P.tailL P.tailR :=
    to_full _ h (remove_first_left _ (P.intL _)) (rightTail _ (P.intR _))
      (fun i eq => left_right_ne (Nat.succ_lt_succ P.hk)
        (i := i.succ) ((P.intL y _).2.symm.trans
          ((congrArg ((P.net y).head i.succ) eq).trans (P.intR y _).2)))
  have lift := path.map (addFirst (P.L 0)) (fun _ _ _ _ e => (addFirst_inj e).2)
    (fun _ _ _ _ e => rest_flip _ e) (P.fixedIff y)
  have eq : addFirst (P.L 0) P.tailL = P.L := addFirst_eta _
  rw [eq] at lift
  exact lift

noncomputable def tailChain : Chain k where
  labels := (P.tail P.B).labels
  head := (P.tail P.B).head
  left := P.tailL
  right := P.tailC
  left_mem i := (remove_first_left _ (P.intL P.B) i).1
  right_mem i := (remove_first_right _ (P.intC P.B) P.closingB i).1
  diff _ := P.diff _
  head_left i := (remove_first_left _ (P.intL P.B) i).2
  head_right i := (remove_first_right _ (P.intC P.B) P.closingB i).2

theorem tailAlias : P.tailChain.head P.endPos (P.tailChain.right P.endPos) =
    P.tailChain.head P.endPos P.e := by
  change (removeFirst k).outside ((P.net P.B).head P.endPos.succ (P.C P.endPos.succ)) =
    (removeFirst k).outside ((P.net P.B).head P.endPos.succ P.e)
  rw [P.tail_last,(P.closingB _ rfl).2,(P.intE _).2]
  exact (removeFirst k).outside_lo 0

theorem tailRay : P.tailR = Chain.set P.tailC P.endPos P.e := by
  funext i
  by_cases e : i = P.endPos
  · subst i
    rw [Chain.set_self]
    change P.R P.endPos.succ = P.e
    rw [P.tail_last,P.Rlast]
  · rw [Chain.set_other _ e]
    have ne : i.val + 1 ≠ k := fun eq => e ((lastPos_unique P.hk).mp eq)
    simp [tailR,tailC,R,C,D,turn,ne]

theorem omitCenter (h : H k) :
    Hamilton (fun z => P.fixed P.B z ∧ z ≠ P.center) Flip P.L P.E := by
  have mem : P.e ∈ P.tailChain.labels P.endPos := by
    change P.e ∈ (P.net P.B).labels P.endPos.succ
    rw [P.tail_last]
    exact (P.intE _).1
  have l : P.e ≠ P.tailChain.left P.endPos := by
    change P.e ≠ P.L P.endPos.succ
    rw [P.tail_last]; exact Ne.symm P.Lne
  have r : P.e ≠ P.tailChain.right P.endPos := by
    change P.e ≠ P.C P.endPos.succ
    rw [P.tail_last]; exact Ne.symm P.Cne
  have path : Hamilton (fun t => (P.tail P.B).Valid t ∧ t ≠ P.tailR) Flip P.tailL P.tailC := by
    rw [P.tailRay]
    exact P.tailChain.omit_alt h mem l r P.tailAlias
  have eqL : addFirst (P.L 0) P.tailL = P.L := addFirst_eta _
  have eqE : addFirst (P.L 0) P.tailC = P.E := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simp [tailC,E,firstBreak]
  rw [← eqL,← eqE]
  apply path.map (addFirst (P.L 0)) (fun _ _ _ _ e => (addFirst_inj e).2)
    (fun _ _ _ _ e => rest_flip _ e)
  intro z
  rw [P.fixedIff]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,ne⟩
    exact ⟨t,⟨ht,fun eq => ne (by rw [eq];rfl)⟩,rfl⟩
  · rintro ⟨t,⟨ht,ne⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,fun e => ne (addFirst_inj e).2⟩

/-- The only possible first departure in a row without crossings is
at a true exit. Consequently all non-initial labels agree with the
distinguished right state. -/
theorem rigidTail (simple : P.SimpleLast) (thin : P.Slim w) (hy : P.rows.Valid y)
    (nj : ¬ HasJump (P.net y))
    (uniq : ∀ i : Fin (k+1), 0 < i.val → i.val < k → ∀ a ∈ (P.net y).labels i,
      (P.net y).head i a = rightHead i → a = P.C i)
    {z : State (k+1)} (hz : (P.net y).Valid z) (active : ¬ Exit (P.net y) 0 (z 0)) :
    z ∘ Fin.succ = P.tailR := by
  have no : ∀ i, i.val < k → ¬ Exit (P.net y) i (z i) := by
    intro i hi he
    by_cases zero : i = 0
    · subst i; exact active he
    have nz : i.val ≠ 0 := fun e => zero (Fin.ext e)
    exact P.noInternal simple hy ⟨i,by omega,by omega,z i,he⟩
  have ray := onlyRight _ nj hz no
  funext j
  change z j.succ = P.R j.succ
  by_cases lt : j.succ.val < k
  · have e := uniq j.succ (by simp) lt _ (hz.1 _) (ray _)
    have ne : j.val + 1 ≠ k := Nat.ne_of_lt lt
    exact e.trans (by simp [C,D,R,turn,ne])
  have e : j.succ = Fin.last k := Fin.ext (by simp at lt ⊢; omega)
  rw [e,P.Rlast]
  exact P.uniqueExit thin hy ⟨hz.1 _,(ray _).trans (by simp [rightHead])⟩

/-- With no nonlocal forward choice, every potential right step at
a non-final position already had its present head before projection. -/
theorem priorHead (nj : ¬HasJump P.G) {i j : Fin (k+1)} (lt : i.val < k)
    {a : Nat} (ma : a ∈ (P.net y).labels i)
    (eq : (P.net y).head i a = some j) :
    P.G.head (P.D.lo i) a = some (P.D.lo j) := by
  rcases P.projectedHead eq with e | ⟨t,e,_⟩
  · exact e
  · exact (nj ⟨P.D.lo i,P.D.hi t,by simp [D]; omega,a,ma,e⟩).elim

theorem noJumpRow (nj : ¬ HasJump P.G) (y : State m) : ¬ HasJump (P.net y) := by
  rintro ⟨i,j,ij,a,ma,e⟩
  exact nj ⟨P.D.lo i,P.D.lo j,ij,a,ma,P.priorHead nj (by omega) ma e⟩

theorem allDistinct (thin : P.Slim (P.l P.root)) {i : Fin (k+1+m)} {a b : Nat}
    (ma : a ∈ P.G.labels i) (mb : b ∈ P.G.labels i)
    (eq : P.G.head i a = P.G.head i b) : a = b := by
  by_cases ne : i ≠ P.root
  · exact P.noAlias thin ne ma mb eq
  have ii := Classical.byContradiction ne
  subst i
  by_cases ab : a = b
  · exact ab
  have ka := thin _ _ _ mb ma (Ne.symm ab) eq.symm
  have kb := thin _ _ _ ma mb ab eq
  have nk := P.knot_ne
  have nc := P.lr_head P.root
  unfold keep at ka kb
  grind

theorem plainOnly (simple : P.SimpleLast) (nj : ¬ HasJump P.G)
    (thin : P.Slim (P.l P.root)) (hy : P.rows.Valid y)
    {z : State (k+1)} (hz : (P.net y).Valid z) (ne : z 0 ≠ P.L 0) :
    z = P.R := by
  have active : ¬ Exit (P.net y) 0 (z 0) := by
    intro he
    exact ne (P.allDistinct thin he.1 (P.left _).1
      (((P.headNone hy _ _).mp he.2).trans P.left_root.symm))
  have uniq : ∀ i : Fin (k+1), i.val < k → ∀ a ∈ (P.net y).labels i,
      (P.net y).head i a = rightHead i → a = P.C i := by
    intro i lt a ma e
    let j : Fin (k+1) := ⟨i.val+1,by omega⟩
    have h : (P.net y).head i a = some j := by rw [e];simp [rightHead,lt,j]
    exact P.allDistinct thin ma (P.c_mem _)
      ((P.priorHead nj lt ma h).trans
        (((P.forward _ (by change i.val+1 < k+1+m; omega)).2).trans (right_lo i (by omega))).symm)
  have no : ∀ i, i.val < k → ¬ Exit (P.net y) i (z i) := by
    intro i hi he
    by_cases zero : i = 0
    · subst i; exact active he
    have nz : i.val ≠ 0 := fun e => zero (Fin.ext e)
    exact P.noInternal simple hy ⟨i,by omega,by omega,z i,he⟩
  have eq := P.rigidTail simple thin hy (P.noJumpRow nj y) (fun i _ => uniq i) hz active
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [P.R0]
    exact uniq 0 P.hk _ (hz.1 _) (onlyRight _ (P.noJumpRow nj y) hz no _)
  | succ j => exact congrFun eq j

theorem plainFixed (simple : P.SimpleLast) (nj : ¬ HasJump P.G)
    (thin : P.Slim (P.l P.root)) (hy : P.rows.Valid y) (z : State (k+1)) :
    P.fixed y z ↔ (P.net y).Valid z ∧ z ≠ P.R := by
  refine and_congr_right fun hz => ⟨?_,?_⟩
  · rintro e rfl; exact P.LR0 e.symm
  · intro ne
    exact Classical.byContradiction (fun neq => ne (P.plainOnly simple nj thin hy hz neq))

theorem plainPair (h : ∀ j, j ≤ k+1+m → H j) (simple : P.SimpleLast)
    (nj : ¬ HasJump P.G) (thin : P.Slim (P.l P.root)) : P.LastPair := by
  intro y hy _ _
  have hb := (P.ext (h _ (by omega))).ends.2
  have early := ((P.fixedPath (h _ (by omega)) y).rev Flip.symm).congr
    (P.plainFixed simple nj thin hy)
  have late := P.omitCenter (h _ (by omega))
  have edge : Flip P.R P.center := by
    have z : addFirst (P.R 0) P.tailR = P.R := addFirst_eta _
    have f := first_flip P.tailR (Ne.symm P.LR0)
    rw [z] at f
    exact f
  exact endDouble (P.prefixPath (h _ (by omega)) y).ends.2
    (P.prefixPath (h _ (by omega)) P.B).ends.2
    (P.fixedPath (h _ (by omega)) P.B).ends.2.1 edge edge.ne early
    (late.congr (fun z => by
      change P.fixed P.B z ∧ z ≠ P.center ↔ (P.net P.B).Valid z ∧ z ≠ P.R ∧ z ≠ P.center
      rw [P.plainFixed simple nj thin hb,and_assoc]))

theorem plainCase (h : ∀ j, j ≤ k+1+m → H j) (simple : P.SimpleLast)
    (nj : ¬ HasJump P.G) (thin : P.Slim (P.l P.root)) : P.Goal :=
  P.ofLastPair h (P.plainPair h simple nj thin)

end ClockFrame
end Pivot
