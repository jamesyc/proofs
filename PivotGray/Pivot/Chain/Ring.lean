module
public import Pivot.Chain.Criterion
public import Pivot.Chain.Excursion

/-!
# A prefix carrying a closing step

Deleting the first coordinate of a clockwise prefix identifies its
two boundary heads with the root. The remaining graph is an ordinary
full chain, with both boundary labels retained literally.
-/
@[expose] public section
namespace Pivot
namespace Line
variable {k : Nat}

def removeFirst (k : Nat) : Split (Fin 1) (Fin k) (Fin (k+1)) where
  lo _ := 0
  hi := Fin.succ
  tag := Fin.cases (Sum.inl 0) Sum.inr
  tag_lo i := by have : i = 0 := by omega
                 subst i; rfl
  tag_hi j := Fin.cases_succ j
  onto v := by
    cases v using Fin.cases with
    | zero => exact .inl ⟨0,rfl⟩
    | succ j => exact .inr ⟨j,rfl⟩

@[simp] theorem removeFirst_lo (i : Fin 1) : (removeFirst k).lo i = 0 := rfl
@[simp] theorem removeFirst_hi (j : Fin k) : (removeFirst k).hi j = j.succ := rfl

def addFirst (a : Nat) (x : State k) : State (k+1) :=
  (removeFirst k).paste (fun _ => a) x

@[simp] theorem addFirst_zero (a : Nat) (x : State k) : addFirst a x 0 = a :=
  (removeFirst k).paste_lo _ _ 0

@[simp] theorem addFirst_succ (a : Nat) (x : State k) (i : Fin k) :
    addFirst a x i.succ = x i := (removeFirst k).paste_hi _ _ _

theorem addFirst_eta (x : State (k+1)) : addFirst (x 0) (x ∘ Fin.succ) = x :=
  (removeFirst k).paste_eta x

theorem addFirst_inj {a b : Nat} {x y : State k} (h : addFirst a x = addFirst b y) :
    a = b ∧ x = y := by
  have e := (removeFirst k).paste_inj h
  exact ⟨congrFun e.1 0,e.2⟩

theorem first_flip {a b : Nat} (x : State k) (h : a ≠ b) :
    Flip (addFirst a x) (addFirst b x) :=
  (removeFirst k).flip_lo x ⟨0,h,fun j hj => by omega⟩

theorem rest_flip (a : Nat) {x y : State k} (h : Flip x y) :
    Flip (addFirst a x) (addFirst a y) :=
  (removeFirst k).flip_hi _ h

theorem first_valid (G : Line (k+1)) {a : Nat} (ha : Exit G 0 a) (x : State k) :
    G.Valid (addFirst a x) ↔ (G.exterior (removeFirst k)).Valid x := by
  let D := removeFirst k
  have ok : (G.interior D x).Valid (fun _ => a) := by
    refine (single_valid _ _).mpr ⟨ha.1,?_⟩
    change D.resolve _ (G.head 0 a) = none
    rw [ha.2,Split.resolve_none]
  exact (G.pasted_valid D _ _).trans (and_iff_left ok)

theorem first_head_eq (G : Line (k+1)) {a : Nat} (x : State k) :
    G.Valid (addFirst a x) ↔ (G.exterior (removeFirst k)).Valid x ∧
      a ∈ G.labels 0 ∧ (removeFirst k).resolve (G.fixed (removeFirst k) x) (G.head 0 a) = none :=
  (G.pasted_valid (removeFirst k) _ _).trans (and_congr_right fun _ => single_valid _ _)

theorem remove_first_left (G : Line (k+1)) {l : State (k+1)} (hl : Left G l) :
    Left (G.exterior (removeFirst k)) (l ∘ Fin.succ) := by
  intro i
  refine ⟨(hl _).1,?_⟩
  change (removeFirst k).outside (G.head i.succ (l i.succ)) = _
  rw [(hl _).2]
  by_cases h : 0 < i.val
  · let j : Fin k := ⟨i.val-1,by omega⟩
    have e : leftHead i.succ = some j.succ := by
      simp [leftHead,j,Fin.ext_iff]
      omega
    rw [e]
    exact ((removeFirst k).outside_hi j).trans (by simp [leftHead,h,j])
  · have e : leftHead i.succ = some (0 : Fin (k+1)) := by
      simp [leftHead,Fin.ext_iff]; omega
    rw [e]
    exact ((removeFirst k).outside_lo 0).trans (by simp [leftHead,h])

theorem remove_first_right (G : Line (k+1)) {c : State (k+1)}
    (hf : Forward G c) (hc : Closing G c) :
    Right (G.exterior (removeFirst k)) (c ∘ Fin.succ) := by
  intro i
  by_cases h : i.val+1 < k
  · obtain ⟨m,e⟩ := hf i.succ (by simp; omega)
    refine ⟨m,?_⟩
    change (removeFirst k).outside (G.head i.succ (c i.succ)) = _
    let j : Fin k := ⟨i.val+1,h⟩
    have eq : rightHead i.succ = some j.succ := by simp [rightHead,h,j]
    rw [e,eq]
    exact ((removeFirst k).outside_hi j).trans (by simp [rightHead,h,j])
  · obtain ⟨m,e⟩ := hc i.succ (by simp; omega)
    refine ⟨m,?_⟩
    change (removeFirst k).outside (G.head i.succ (c i.succ)) = _
    rw [e]
    exact ((removeFirst k).outside_lo 0).trans (by simp [rightHead,h])

end Line

/-- A labelled clockwise prefix. The first label of the all-left
state is the designated exit, and the last clockwise label closes
the cycle. The prefix has at least three positions. -/
structure Ring (k : Nat) where
  G : Line (k+1)
  l : State (k+1)
  c : State (k+1)
  size : 2 ≤ k
  left : Line.Left G l
  forward : Line.Forward G c
  closing : Line.Closing G c
  diff : ∀ i, l i ≠ c i

namespace Ring
open Line
variable {k : Nat} (P : Ring k)

def a := P.l 0
def E := firstBreak P.l P.c
def B := P.G.exterior (removeFirst k)
def L := P.l ∘ Fin.succ
def R := P.c ∘ Fin.succ

theorem B_left : Left P.B P.L := remove_first_left _ P.left
theorem B_right : Right P.B P.R := remove_first_right _ P.forward P.closing

def base : Chain k where
  labels := P.B.labels
  head := P.B.head
  left := P.L
  right := P.R
  left_mem i := (P.B_left i).1
  right_mem i := (P.B_right i).1
  diff i := P.diff i.succ
  head_left i := (P.B_left i).2
  head_right i := (P.B_right i).2

theorem exit_a : Exit P.G 0 P.a := ⟨(P.left 0).1,(P.left 0).2⟩

theorem break_eq : addFirst P.a P.R = P.E := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simp [E,R,firstBreak]

theorem left_eq : addFirst P.a P.L = P.l := addFirst_eta _

theorem ports_ne : P.L ≠ P.R := by
  intro h
  have hk := P.size
  exact P.diff ((⟨0,by omega⟩ : Fin k).succ) (congrFun h _)

def Sheet (b : Nat) (x : State (k+1)) : Prop := P.G.Valid x ∧ x 0 = b

theorem sheet_iff {b : Nat} (hb : Exit P.G 0 b) (x : State (k+1)) :
    P.Sheet b x ↔ ∃ y, P.B.Valid y ∧ addFirst b y = x := by
  constructor
  · rintro ⟨hx,eq⟩
    refine ⟨x ∘ Fin.succ,?_,?_⟩
    · apply (first_valid P.G hb _).mp
      rwa [← eq,addFirst_eta]
    · rw [← eq,addFirst_eta]
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(first_valid P.G hb _).mpr hy,addFirst_zero _ _⟩

theorem sheet_path (h : H k) {b : Nat} (hb : Exit P.G 0 b) :
    Hamilton (P.Sheet b) Flip (addFirst b P.L) (addFirst b P.R) := by
  have p : Hamilton P.B.Valid Flip P.L P.R := h P.base
  exact p.map (addFirst b) (fun _ _ _ _ e => (addFirst_inj e).2)
    (fun _ _ _ _ e => rest_flip b e) (P.sheet_iff hb)

end Ring
end Pivot
