module
public import Pivot.Local.RowPair
public import Pivot.Chain.Induction
public import Pivot.Chain.Omission

/-!
# Splitting a one-ended clockwise line at its last internal exit

The prefix has k+1 positions, the exterior has m. All ordinary rows
have the same two labelled ports. The last row has a distinguished
closing label, and the right-to-break listing is unconditional under
the induction hypothesis.
-/

@[expose] public section
namespace Pivot
open Line

structure ClockFrame (k m : Nat) where
  G : Line (k+1+m)
  l : State (k+1+m)
  c : State (k+1+m)
  e : Nat
  hk : 0 < k
  hm : 0 < m
  left : Left G l
  forward : Forward G c
  closing : Closing G c
  diff : ∀ i, l i ≠ c i
  exit : Exit G ((Fin.last k).castAdd m) e
  final : ∀ i a, Exit G i a → i.val ≤ k
  extra : ¬ Binary G l c ⟨0,by omega⟩ ∨ ¬ HasJump G

/-- Two projected rows, labelled by the two Boolean values. -/
def Double {V : Type} (U V' : V → Prop) (z : V × Bool) : Prop :=
  if z.2 then V' z.1 else U z.1

namespace ClockFrame
variable {k m : Nat} (P : ClockFrame k m)

def D (_P : ClockFrame k m) := interval (k+1) m
def rows := P.G.exterior P.D
def X := P.l ∘ P.D.hi
def B := P.c ∘ P.D.hi
def L := P.l ∘ P.D.lo
def C := P.c ∘ P.D.lo
def R := turn (k := k+1) (m := m) P.c P.e
def E := firstBreak P.L P.C
noncomputable def net (y : State m) := P.G.interior P.D y
noncomputable def row := P.D.row (fun y => (P.net y).Valid)

def Goal := Hamilton P.G.Valid Flip P.l (firstBreak P.l P.c)

def LastPort := Hamilton (P.net P.B).Valid Flip P.L P.E

def FirstPair := ∀ y, P.rows.Valid y → y ≠ P.B → Flip P.X y →
    Hamilton (Double (P.net P.X).Valid (P.net y).Valid) (StripAdj Flip) (P.L,false) (P.R,true)

def LastPair := ∀ y, P.rows.Valid y → y ≠ P.X → Flip y P.B →
    Hamilton (Double (P.net y).Valid (P.net P.B).Valid) (StripAdj Flip) (P.R,false) (P.E,true)

def SimpleLast := ¬ InternalExit (P.net P.B) ∧ ¬ HasJump (P.net P.B)

theorem ext (h : H m) : Hamilton P.rows.Valid Flip P.X P.B :=
  to_full _ h (ext_left P.G P.left) (ext_final P.G P.forward
    (final_closing P.G P.closing (Nat.zero_lt_succ k))) (fun _ => P.diff _)

theorem different : P.X ≠ P.B := by
  have hm := P.hm
  intro e
  exact P.diff _ (congrFun e ⟨0,hm⟩)

theorem intL (y : State m) : Left (P.net y) P.L := int_left _ P.left _
theorem intC (y : State m) : Forward (P.net y) P.C := int_forward _ P.forward _
theorem closingB : Closing (P.net P.B) P.C :=
  int_close_final _ P.forward P.closing P.hm (Nat.zero_lt_succ k)

theorem intE (y : State m) : Exit (P.net y) (Fin.last k) P.e := by
  refine ⟨P.exit.1,?_⟩
  change P.D.resolve _ (P.G.head ((Fin.last k).castAdd m) P.e) = none
  rw [P.exit.2,Split.resolve_none]

theorem exit' : Exit P.G ((lastPos (k+1) (Nat.zero_lt_succ k)).castAdd m) P.e := by
  have eq : lastPos (k+1) (Nat.zero_lt_succ k) = Fin.last k := by
    apply Fin.ext; simp [lastPos]
  rw [eq]; exact P.exit

theorem intR (y : State m) : Right (P.net y) P.R :=
  int_right_exit _ P.forward (Nat.zero_lt_succ k) P.exit' _

theorem prefixPath (h : H (k+1)) (y : State m) :
    Hamilton (P.net y).Valid Flip P.L P.R :=
  full _ h (Nat.succ_lt_succ P.hk) (P.intL _) (P.intR _)

theorem er (h : ∀ j, j ≤ k+1 → H j) :
    Hamilton (P.net P.B).Valid Flip P.R P.E := by
  apply Hamilton.rev _ Flip.symm
  apply ER _ (Nat.succ_lt_succ P.hk) h (P.intL _) (P.intR _) P.closingB _ (fun _ => P.diff _)
  intro i hi
  simp [R,turn,show i.val ≠ k by omega,C,D]

theorem plan (h : H (k+1)) :
    RowPair P.rows.Valid Flip P.row Flip (P.D.paste P.L) (P.D.paste P.R) := by
  refine ⟨Flip.symm,Flip.symm,?_,fun y _ => P.D.row_path (P.prefixPath h y),?_,?_⟩
  · rintro y _ z _ ne _ ⟨p,_,rfl⟩ ⟨q,_,e⟩
    exact ne (P.D.paste_inj e).2.symm
  · exact fun _ _ e => P.D.flip_hi _ e
  · exact fun _ _ e => P.D.flip_hi _ e

theorem pasteE : P.D.paste P.E P.B = firstBreak P.l P.c :=
  paste_break (Nat.zero_lt_succ k) P.l P.c

theorem finish (h : Hamilton (RowUnion P.rows.Valid P.row) Flip
    (P.D.paste P.L P.X) (P.D.paste P.E P.B)) : P.Goal := by
  have e : P.D.paste P.L P.X = P.l := P.D.paste_eta P.l
  rw [e,P.pasteE] at h
  exact h.congr (P.G.rows_valid P.D)

theorem ofLastPort (h : ∀ j, j ≤ k+1+m → H j) (p : P.LastPort) : P.Goal := by
  obtain ⟨z,eq,path⟩ := P.G.weave P.D (T := fun z => z = P.E)
    (P.ext (h m (by omega))) (fun y _ _ => P.prefixPath (h _ (by omega)) y)
    ⟨P.E,rfl,p⟩ ⟨P.E,rfl,P.er (fun j hj => h j (by omega))⟩
  change z = P.E at eq
  subst z
  have e : P.D.paste P.L P.X = P.l := P.D.paste_eta P.l
  rw [e,P.pasteE] at path
  exact path

theorem mapPair {x y : State m} {a b : State (k+1)} (edge : Flip x y)
    (path : Hamilton (Double (P.net x).Valid (P.net y).Valid) (StripAdj Flip)
      (a,false) (b,true)) :
    Hamilton (fun z => P.row x z ∨ P.row y z) Flip (P.D.paste a x) (P.D.paste b y) := by
  let f : State (k+1) × Bool → State (k+1+m) :=
    fun z => P.D.paste z.1 (if z.2 then y else x)
  have inj : ∀ r s, f r = f s → r = s := by
    rintro ⟨p,i⟩ ⟨q,j⟩ eq
    obtain ⟨hp,hb⟩ := P.D.paste_inj eq
    refine Prod.ext hp ?_
    cases i <;> cases j <;> simp at hb ⊢
    · exact edge.ne hb
    · exact edge.ne hb.symm
  have steps : ∀ r s, StripAdj Flip r s → Flip (f r) (f s) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ (⟨e,h⟩|⟨h,e⟩)
    · change i = j at h
      subst j
      exact P.D.flip_lo _ e
    · change p = q at h
      subst q
      exact P.D.flip_hi _ (by cases i <;> cases j <;> simp at e ⊢
                              · exact edge
                              · exact edge.symm)
  apply path.map f (fun r _ s _ => inj r s) (fun r _ s _ => steps r s)
  intro z
  constructor
  · rintro (⟨p,hp,rfl⟩ | ⟨q,hq,rfl⟩)
    · exact ⟨(p,false),hp,rfl⟩
    · exact ⟨(q,true),hq,rfl⟩
  · rintro ⟨⟨p,i⟩,hp,rfl⟩
    cases i
    · exact .inl ⟨p,hp,rfl⟩
    · exact .inr ⟨p,hp,rfl⟩

theorem ofFirstPair (h : ∀ j, j ≤ k+1+m → H j) (p : P.FirstPair) : P.Goal := by
  apply P.finish
  exact (P.plan (h _ (by omega))).firstTwo (P.ext (h _ (by omega))) P.different
    (P.D.row_path (P.er fun j hj => h j (by omega)))
    (fun y hy ne e => P.mapPair e (p y hy ne e))

theorem ofLastPair (h : ∀ j, j ≤ k+1+m → H j) (p : P.LastPair) : P.Goal := by
  apply P.finish
  exact (P.plan (h _ (by omega))).lastTwo (P.ext (h _ (by omega))) P.different
    (P.D.row_path (P.er fun j hj => h j (by omega)))
    (fun y hy ne e => P.mapPair e (p y hy ne e))

theorem lastPort_of_full (h : FullClock (k+1)) (rich : ¬P.SimpleLast) : P.LastPort := by
  have alt : InternalExit (P.net P.B) ∨ HasJump (P.net P.B) := by
    apply Classical.byContradiction
    intro no
    exact rich ⟨fun hi => no (.inl hi),fun hj => no (.inr hj)⟩
  have size : 2 < k+1 := by
    rcases alt with ⟨i,_,_,_⟩ | ⟨i,j,_,_⟩ <;> omega
  exact h _ _ _ size (P.intL _) (P.intC _) P.closingB (fun _ => P.diff _)
    ⟨Fin.last k,rfl,P.e,P.intE _⟩ alt

/-- Internal exits and forward jumps not touching the exterior remain
literal choices in the last projection. -/
theorem noEarlier (h : P.SimpleLast) (i : Fin (k+1)) (hi : 0 < i.val)
    (lt : i.val < k) (a : Nat) (ex : Exit P.G (i.castAdd m) a) : False := by
  apply h.1
  refine ⟨i,hi,by omega,a,ex.1,?_⟩
  change P.D.resolve _ (P.G.head (i.castAdd m) a) = none
  rw [ex.2,Split.resolve_none]

theorem noJumpInside (h : P.SimpleLast) (i j : Fin (k+1))
    (ij : i.val + 1 < j.val) (a : Nat) (mem : a ∈ P.G.labels (i.castAdd m))
    (eq : P.G.head (i.castAdd m) a = some (j.castAdd m)) : False := by
  apply h.2
  refine ⟨i,j,ij,a,mem,?_⟩
  change P.D.resolve _ (P.G.head (i.castAdd m) a) = some j
  rw [eq]
  exact P.D.resolve_lo _ _

end ClockFrame

namespace Line

/-- The remaining one-ended assertion, after the final projection has
neither a forward jump nor an internal exit. -/
def RemainingClock (n : Nat) : Prop :=
  ∀ k m, k+1+m = n → ∀ P : ClockFrame k m, P.SimpleLast → P.Goal

theorem oneClock_of_residual {n : Nat} (h : ∀ j, j ≤ n → H j)
    (fullClock : ∀ j, j < n → FullClock j) (residual : RemainingClock n) : OneClock n := by
  intro G l c hn hl hf hc diff inside noLast extra
  obtain ⟨t,tp,_,e,te⟩ := inside
  obtain ⟨i,⟨a,ea⟩,max⟩ := bounded_max Fin.val
    (fun i => ∃ a, Exit G i a) ⟨t,e,te⟩ n (fun i _ => Nat.le_of_lt i.isLt)
  have ti := max t ⟨e,te⟩
  have lt : i.val + 1 < n := by
    by_cases last : i.val + 1 = n
    · exact (noLast i last a ea).elim
    · omega
  suffices ∀ k m, k+1+m = n → k = i.val → Hamilton G.Valid Flip l (firstBreak l c) from
    this i.val (n-(i.val+1)) (by omega) rfl
  intro k m eq ki
  subst n
  have idx : (Fin.last k).castAdd m = i := Fin.ext ki
  let P : ClockFrame k m := ⟨G,l,c,a,by omega,by omega,hl,hf,hc,diff,
    idx.symm ▸ ea,fun j b ex => Nat.le_trans (max j ⟨b,ex⟩) (Nat.le_of_eq ki.symm),extra⟩
  by_cases simple : P.SimpleLast
  · exact residual k m rfl P simple
  · exact P.ofLastPort h (P.lastPort_of_full (fullClock _ (by omega)) simple)

end Line
end Pivot
