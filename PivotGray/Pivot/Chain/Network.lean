module
public import Pivot.Chain.Weave
public import Pivot.Chain.Small

/-!
# Parent networks and initial intervals

A network has no distinguished choices. End conditions on an interval are
predicates on its head function. They can survive projection even when two
distinct atoms become parallel. Heads and labels stay separate throughout.
-/
@[expose] public section
namespace Pivot

abbrev State (n : Nat) := Fin n → Nat

/-- A network of labeled parent choices on a finite vertex type. -/
structure Net (V : Type) where
  labels : V → List Nat
  head : V → Nat → Option V

namespace Net

variable {A B V : Type} (G : Net V) (D : Split A B V)

def parent (x : V → Nat) (i : V) := G.head i (x i)

def Valid (x : V → Nat) : Prop :=
  (∀ i, x i ∈ G.labels i) ∧ ∀ i, Escapes (G.parent x) i

/-- Choices on the exterior, with all promoted vertices treated as roots. -/
def exterior : Net B where
  labels j := G.labels (D.hi j)
  head j a := D.outside (G.head (D.hi j) a)

/-- Actual exterior heads, before collapsing the roots. -/
def fixed (y : B → Nat) (j : B) : Option V := G.head (D.hi j) (y j)

/-- The projected network on the promoted vertices. -/
noncomputable def interior (y : B → Nat) : Net A where
  labels i := G.labels (D.lo i)
  head i a := D.resolve (G.fixed D y) (G.head (D.lo i) a)

theorem pasted_valid (x : A → Nat) (y : B → Nat) :
    G.Valid (D.paste x y) ↔
      (G.exterior D).Valid y ∧ (G.interior D y).Valid x := by
  have he : ∀ j, G.parent (D.paste x y) (D.hi j) = G.fixed D y j := by
    intro j
    simp [parent,fixed]
  have hlow : (fun a => D.resolve (G.fixed D y) (G.parent (D.paste x y) (D.lo a))) =
      (G.interior D y).parent x := by
    funext i
    simp [parent,interior]
  have hp := D.escapes_iff (G.fixed D y) _ he
  rw [hlow] at hp
  constructor
  · rintro ⟨mem,h⟩
    obtain ⟨out,inn⟩ := hp.mp h
    refine ⟨⟨?_,out⟩,⟨?_,inn⟩⟩
    · intro j; simpa [exterior] using mem (D.hi j)
    · intro i; simpa [interior] using mem (D.lo i)
  · rintro ⟨⟨mo,ho⟩,⟨mi,hi⟩⟩
    refine ⟨?_,hp.mpr ⟨ho,hi⟩⟩
    intro v
    rcases D.onto v with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [D.paste_lo]; exact mi i
    · rw [D.paste_hi]; exact mo j

theorem rows_valid (p : V → Nat) :
    (∃ y, (G.exterior D).Valid y ∧ D.row (fun z => (G.interior D z).Valid) y p) ↔
      G.Valid p := by
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact (G.pasted_valid D _ _).mpr ⟨hy,hx⟩
  · intro h
    have hx := (G.pasted_valid D (p ∘ D.lo) (p ∘ D.hi)).mp
      (by rw [D.paste_eta]; exact h)
    exact ⟨_,hx.1,_,hx.2,D.paste_eta p⟩

theorem weave {T : (A → Nat) → Prop} {l r : A → Nat} {s t : B → Nat}
    (h : Hamilton (G.exterior D).Valid Flip s t)
    (paths : ∀ y, (G.exterior D).Valid y → y ≠ t →
      Hamilton (G.interior D y).Valid Flip l r)
    (lastL : ∃ w, T w ∧ Hamilton (G.interior D t).Valid Flip l w)
    (lastR : ∃ w, T w ∧ Hamilton (G.interior D t).Valid Flip r w) :
    ∃ w, T w ∧ Hamilton G.Valid Flip (D.paste l s) (D.paste w t) := by
  obtain ⟨w,hw,hp⟩ := D.weave (F := fun z => (G.interior D z).Valid) h paths lastL lastR
  exact ⟨w,hw,hp.congr (G.rows_valid D)⟩

theorem snake {l r : A → Nat} {s t : B → Nat}
    (h : Hamilton (G.exterior D).Valid Flip s t)
    (paths : ∀ y, (G.exterior D).Valid y → Hamilton (G.interior D y).Valid Flip l r) :
    ∃ w, (w = l ∨ w = r) ∧ Hamilton G.Valid Flip (D.paste l s) (D.paste w t) := by
  have ht : (G.exterior D).Valid t := by
    obtain ⟨xs,_,mem,_,_,tl⟩ := h
    exact (mem t).mp (List.mem_of_getLast? tl)
  exact G.weave D h (fun y hy _ => paths y hy)
    ⟨r,.inr rfl,paths t ht⟩ ⟨l,.inl rfl,(paths t ht).rev Flip.symm⟩

end Net

def Chain.net {n : Nat} (C : Chain n) : Net (Fin n) := ⟨C.labels,C.head⟩

/-- The initial k positions and the remaining m positions. -/
def interval (k m : Nat) : Split (Fin k) (Fin m) (Fin (k+m)) where
  lo := Fin.castAdd m
  hi := Fin.natAdd k
  tag := Fin.addCases Sum.inl Sum.inr
  tag_lo _ := Fin.addCases_left _
  tag_hi _ := Fin.addCases_right _
  onto v := by
    cases v using Fin.addCases with
    | left i => exact .inl ⟨i,rfl⟩
    | right j => exact .inr ⟨j,rfl⟩

@[simp] theorem interval_lo {k m} (i : Fin k) :
    (interval k m).lo i = i.castAdd m := rfl

@[simp] theorem interval_hi {k m} (i : Fin m) :
    (interval k m).hi i = i.natAdd k := rfl

/-- A parent network whose indices form a line. -/
abbrev Line (n : Nat) := Net (Fin n)

namespace Line

variable {n : Nat} (G : Line n)

def Left (l : State n) : Prop :=
  ∀ i, l i ∈ G.labels i ∧ G.head i (l i) = leftHead i

def Right (r : State n) : Prop :=
  ∀ i, r i ∈ G.labels i ∧ G.head i (r i) = rightHead i

def Forward (r : State n) : Prop :=
  ∀ i : Fin n, i.val + 1 < n → r i ∈ G.labels i ∧ G.head i (r i) = rightHead i

def Backward (l : State n) : Prop :=
  ∀ i : Fin n, 0 < i.val → l i ∈ G.labels i ∧ G.head i (l i) = leftHead i

def Exit (i : Fin n) (e : Nat) : Prop := e ∈ G.labels i ∧ G.head i e = none

def InternalExit : Prop :=
  ∃ i : Fin n, 0 < i.val ∧ i.val + 1 < n ∧ ∃ e, Exit G i e

def Closing (r : State n) : Prop :=
  ∀ i : Fin n, i.val + 1 = n →
    r i ∈ G.labels i ∧ G.head i (r i) = some ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt⟩

def Break (r t : State n) : Prop :=
  ∃ i : Fin n, Exit G i (t i) ∧ ∀ j, j ≠ i → t j = r j

/-- A one-ended line with no restriction on the last right label. -/
def A (n : Nat) : Prop := ∀ (G : Line n) (l r : State n), Left G l → Forward G r →
  ∃ w, Hamilton G.Valid Flip l w

/-- A one-ended line admitting the designated clockwise closing choice. -/
def B (n : Nat) : Prop := ∀ (G : Line n) (l r : State n),
  Left G l → Forward G r → Closing G r → (∀ i, l i ≠ r i) →
  ∃ w, Break G r w ∧ Hamilton G.Valid Flip l w

theorem left_right_ne {i : Fin n} (hn : 1 < n) : leftHead i ≠ rightHead i := by
  unfold leftHead rightHead
  split <;> split <;> simp [Fin.ext_iff] <;> omega

theorem to_full {l r : State n} (h : H n) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) : Hamilton G.Valid Flip l r := by
  let C : Chain n := ⟨G.labels,G.head,l,r,fun i => (hl i).1,fun i => (hr i).1,
    ne,fun i => (hl i).2,fun i => (hr i).2⟩
  exact h C

theorem full {l r : State n} (h : H n) (hn : 1 < n) (hl : Left G l)
    (hr : Right G r) : Hamilton G.Valid Flip l r := by
  apply to_full G h hl hr
  intro i e
  have he := (hl i).2
  rw [e,(hr i).2] at he
  exact left_right_ne hn he.symm

theorem valid_left {l : State n} (hl : Left G l) : G.Valid l := by
  refine ⟨fun i => (hl i).1,fun i => ?_⟩
  suffices ∀ d : Nat, ∀ j : Fin n, j.val < d → Escapes (G.parent l) j from
    this n i i.isLt
  intro d
  induction d with
  | zero => intro j; omega
  | succ d ih =>
    intro j hj
    by_cases hp : 0 < j.val
    · let k : Fin n := ⟨j.val-1,by omega⟩
      exact Escapes.step (j := k) (by simp [Net.parent,(hl j).2,leftHead,hp,k])
        (ih k (by simp only [k]; omega))
    · exact Escapes.exit (by simp [Net.parent,(hl j).2,leftHead,hp])

end Line
end Pivot
