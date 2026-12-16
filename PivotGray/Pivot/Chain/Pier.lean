module
public import Pivot.Chain.JumpBase

/-!
# A punctured strip with two terminal exits

Fix the left state at the last position, and also set the entire
rightmost base row aside. The optional graph on the remaining rows
is connected. The proof uses the strict descent of every neighbour
of the all-left state that still supports the left terminal step.
-/
@[expose] public section
namespace Pivot
open Line

/-- A simple path in the indicated induced graph, not required to be
spanning. -/
def Link {α : Type} (S : α → Prop) (R : α → α → Prop) (x y : α) :=
  ∃ W, (∀ z, W z → S z) ∧ Hamilton W R x y

namespace Link
variable {α : Type} {S : α → Prop} {R : α → α → Prop} {x y z : α}

theorem one (h : S x) : Link S R x x :=
  ⟨_,by rintro _ rfl; exact h,Hamilton.singleton x R⟩

theorem extend (h : Link S R x y) (yz : R y z) (hz : S z) : Link S R x z := by
  obtain ⟨W,sub,path⟩ := h
  obtain ⟨xs,_,em,s,hd,tl⟩ := path
  have a : Steps R [z] := trivial
  refine simpleOfWalk (s.join a tl rfl yz) ?_ (by simp) ?_
  · cases xs with
    | nil => contradiction
    | cons => exact hd
  · intro w hw
    rcases List.mem_append.mp hw with m | m
    · exact sub _ ((em _).mp m)
    · exact (List.mem_singleton.mp m).symm ▸ hz

end Link

/-- A line with two prescribed exits at its last position. The
subscript is the length before that position. -/
structure Pier (k : Nat) where
  G : Line (k+1)
  l : State (k+1)
  r : State (k+1)
  a : Nat
  pos : 0 < k
  left : Left G l
  right : Right G r
  diff : ∀ i, l i ≠ r i
  exit : Exit G (Fin.last k) a
  ab : a ≠ r (Fin.last k)

namespace Pier
variable {k : Nat} (P : Pier k)

abbrev d := P.l (Fin.last k)
abbrev b := P.r (Fin.last k)
abbrev L := P.l ∘ Fin.castAdd 1
abbrev U := P.r ∘ Fin.castAdd 1
def Base (x : State k) := P.G.Valid (addLast x P.b)
def Rest (x : State k) := P.Base x ∧ x ≠ P.U

noncomputable def labels (x : State k) : List Nat := by
  classical
  exact (options P.G x).filter (fun i => decide (x = P.L → i ≠ P.d))

theorem mem {x : State k} {i : Nat} :
    i ∈ P.labels x ↔ P.G.Valid (addLast x i) ∧ (x = P.L → i ≠ P.d) := by
  simp only [labels,List.mem_filter,decide_eq_true_eq,mem_options]

theorem b_exit : Exit P.G (Fin.last k) P.b :=
  ⟨(P.right _).1,(P.right _).2.trans (by simp [rightHead])⟩

theorem da : P.d ≠ P.a := by
  intro eq
  have h := P.exit.2
  rw [← eq,(P.left _).2] at h
  simp [leftHead,P.pos] at h

theorem db : P.d ≠ P.b := P.diff _

theorem LU : P.L ≠ P.U :=
  fun e => P.diff _ (congrFun e ⟨0,P.pos⟩)

theorem base_of {x : State k} {c : Nat} (h : P.G.Valid (addLast x c)) : P.Base x :=
  replaceLast_exit P.G h P.b_exit

theorem both (x : State k) (h : P.Rest x) : P.a ∈ P.labels x ∧ P.b ∈ P.labels x :=
  ⟨P.mem.mpr ⟨replaceLast_exit P.G h.1 P.exit,fun _ => Ne.symm P.da⟩,
   P.mem.mpr ⟨h.1,fun _ => Ne.symm P.db⟩⟩

theorem left_valid : P.G.Valid (addLast P.L P.d) := by
  rw [addLast_eta]
  exact valid_left _ P.left

theorem left_rest : P.Rest P.L := ⟨P.base_of P.left_valid,P.LU⟩

theorem order (h : H k) : Hamilton P.Base Flip P.L P.U := by
  have eq : P.r ∘ Fin.natAdd k = (fun _ : Fin 1 => P.b) := by
    funext j
    have z : j = 0 := by omega
    subst j; rfl
  let G := P.G.interior (interval k 1) (P.r ∘ Fin.natAdd k)
  have base : ∀ x, G.Valid x ↔ P.Base x := by
    intro x
    unfold G
    rw [eq]; exact (tail_valid _ P.b_exit _).symm
  exact (to_full G h (int_left P.G P.left _) (int_right_final P.G P.right (by decide))
    (fun i => P.diff _)).congr base

theorem remaining (h : H k) : ∃ v, Hamilton P.Rest Flip P.L v := by
  obtain ⟨v,_,p⟩ := ((P.order h).rev Flip.symm).uncons (Ne.symm P.LU)
  exact ⟨v,p.rev Flip.symm⟩

def Desc (x : State k) : Prop :=
  ∀ i : Fin k, x i ∈ P.G.labels (i.castAdd 1) ∧
    ∀ j, P.G.head (i.castAdd 1) (x i) = some j → j.val < i.val

theorem left_down (i : Fin (k+1)) (j : Fin (k+1))
    (e : P.G.head i (P.l i) = some j) : j.val < i.val := by
  rw [(P.left i).2] at e
  unfold leftHead at e
  split at e
  · have := congrArg Fin.val (Option.some.inj e)
    simp only at this
    omega
  · contradiction

theorem descent_neighbour {x : State k} (valid : P.G.Valid (addLast x P.d))
    (edge : Flip x P.L) : P.Desc x := by
  obtain ⟨i,_,same⟩ := edge
  intro t
  refine ⟨by simpa using valid.1 (t.castAdd 1),?_⟩
  intro j hj
  by_cases it : t = i
  · subst t
    apply Classical.byContradiction
    intro back
    suffices ∀ v, Escapes (P.G.parent (addLast x P.d)) v → i.val ≤ v.val → False from
      this (i.castAdd 1) (valid.2 _) (Nat.le_refl _)
    intro v ev
    induction ev with
    | @exit v sink =>
      intro high
      by_cases eq : v = i.castAdd 1
      · subst v; simp [Net.parent,hj] at sink
      have lv : addLast x P.d v = P.l v := by
        cases v using Fin.addCases with
        | left q => exact (addLast_low _ _ _).trans (same q (fun e => eq (congrArg _ e)))
        | right q =>
          have nq : q = 0 := by omega
          subst q; exact addLast_high _ _
      have low : i.val < v.val :=
        Nat.lt_of_le_of_ne high (fun e => eq (Fin.ext e.symm))
      simp [Net.parent,lv,(P.left _).2,leftHead,show 0 < v.val by omega] at sink
    | @step v w go _ ih =>
      intro high
      apply ih
      by_cases eq : v = i.castAdd 1
      · subst v
        have e : j = w := Option.some.inj (hj.symm.trans (by simpa [Net.parent] using go))
        omega
      have lv : addLast x P.d v = P.l v := by
        cases v using Fin.addCases with
        | left q => exact (addLast_low _ _ _).trans (same q (fun e => eq (congrArg _ e)))
        | right q =>
          have nq : q = 0 := by omega
          subst q; exact addLast_high _ _
      have low : i.val < v.val :=
        Nat.lt_of_le_of_ne high (fun e => eq (Fin.ext e.symm))
      simp [Net.parent,lv,(P.left _).2,leftHead,show 0 < v.val by omega,Fin.ext_iff] at go
      omega
  · rw [same t it] at hj
    exact P.left_down _ _ hj

theorem descent_ne {x : State k} (d : P.Desc x) (i : Fin k) : x i ≠ P.U i := by
  intro eq
  let j : Fin (k+1) := ⟨i.val+1,by omega⟩
  have h : P.G.head (i.castAdd 1) (x i) = some j := by
    rw [eq]
    exact (P.right _).2.trans (by simp [rightHead,i.isLt,j])
  have := (d i).2 j h
  simp [j] at this
  omega

theorem desc_valid {x : State k} (d : P.Desc x) {a : Nat}
    (m : a ∈ P.G.labels (Fin.last k)) (n : P.G.head (Fin.last k) a ≠ some (Fin.last k)) :
    P.G.Valid (addLast x a) := by
  have down : ∀ i, addLast x a i ∈ P.G.labels i ∧
      ∀ j, P.G.head i (addLast x a i) = some j → j.val < i.val := by
    intro i
    cases i using Fin.addCases with
    | left q => rw [addLast_low]; exact d q
    | right q =>
      have nq : q = 0 := by omega
      subst q
      change addLast x a (Fin.last k) ∈ _ ∧ _
      simp only [show Fin.natAdd k (0 : Fin 1) = Fin.last k from rfl,addLast_high]
      refine ⟨m,?_⟩
      intro j e
      have ne : j ≠ Fin.last k := fun eq => n (e.trans (congrArg some eq))
      have : (Fin.last k).val = k := rfl
      omega
  refine ⟨fun i => (down i).1,?_⟩
  suffices ∀ t, ∀ i : Fin (k+1), i.val < t → Escapes (P.G.parent (addLast x a)) i from
    fun i => this (k+1) i i.isLt
  intro t
  induction t with
  | zero => intro i; omega
  | succ t ih =>
    intro i hi
    cases e : P.G.head i (addLast x a i) with
    | none => exact .exit e
    | some j => exact .step e (ih j (by have := (down i).2 j e; omega))

theorem descent_options {x y : State k} (hx : P.Desc x)
    {a : Nat} (hy : P.G.Valid (addLast y a)) : P.G.Valid (addLast x a) :=
  P.desc_valid hx (by simpa using hy.1 (Fin.last k))
    (by simpa using cannot_loop P.G hy (Fin.last k))

theorem to_left {x : State k} {a : Nat} (hx : P.Rest x)
    (v : P.G.Valid (addLast x a)) :
    Link (fun y => P.Rest y ∧ P.G.Valid (addLast y a)) Flip x P.L := by
  apply orderedReset _ ⟨hx,v⟩
  rintro y ⟨hy,vy⟩ i same
  have good := reset_one P.G P.left y a i vy same
  refine ⟨⟨P.base_of good,?_⟩,good⟩
  intro eq
  exact P.diff _ ((Chain.set_self _ _ _).symm.trans (congrFun eq i))

def Hub (x : State k) := P.Rest x ∧ P.G.Valid (addLast x P.d) ∧ Flip x P.L

theorem stop_short {x : State k} (hx : P.Rest x) (vx : P.G.Valid (addLast x P.d))
    (nx : x ≠ P.L) :
    ∃ y, P.Hub y ∧ Link (fun z => P.Rest z ∧ P.d ∈ P.labels z) Flip x y := by
  obtain ⟨W,sub,p⟩ := P.to_left hx vx
  obtain ⟨y,ly,q⟩ := (p.rev Flip.symm).uncons (Ne.symm nx)
  have endpt := sub y q.ends.1.1
  refine ⟨y,⟨endpt.1,endpt.2,Flip.symm ly⟩,_,?_,q.rev Flip.symm⟩
  intro z hz
  exact ⟨(sub z hz.1).1,P.mem.mpr ⟨(sub z hz.1).2,fun e => (hz.2 e).elim⟩⟩

end Pier
end Pivot
