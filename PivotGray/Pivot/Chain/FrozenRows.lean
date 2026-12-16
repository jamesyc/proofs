module
public import Pivot.Chain.ExitSheet
public import Pivot.Chain.Ring

/-! # A base path starting at an inward row

The suffix begins at the fixed exit. In every suffix assignment the
preceding right step projects to the sink. The prefix can therefore
be traversed between the same two states irrespective of jumps.
-/
@[expose] public section
namespace Pivot.Line
variable {k m n : Nat}

theorem full_remove_right (G : Line (m+1)) {r} (hr : Right G r) :
    Right (G.exterior (removeFirst m)) (r ∘ Fin.succ) := by
  intro j
  refine ⟨(hr _).1,?_⟩
  change (removeFirst m).outside (G.head j.succ (r j.succ)) = _
  rw [(hr j.succ).2]
  by_cases lt : j.val + 1 < m
  · let i : Fin m := ⟨j.val+1,lt⟩
    have eq : rightHead j.succ = some ((removeFirst m).hi i) := by
      simp [rightHead,lt,i]
    rw [eq,(removeFirst m).outside_hi]; simp [rightHead,lt,i]
  · have no : rightHead j.succ = none := by simp [rightHead,lt]
    rw [no]
    exact (show (removeFirst m).outside none = none from rfl).trans (by simp [rightHead,lt])

theorem frozenFirst (G : Line (m+1)) {l r a} (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (h : H m) (ha : Exit G 0 a) :
    Hamilton (frozen G 0 a) Flip (addFirst a (l ∘ Fin.succ)) (addFirst a (r ∘ Fin.succ)) := by
  have p := to_full _ h (remove_first_left G hl) (full_remove_right G hr) (fun _ => ne _)
  apply p.map (addFirst a) (fun _ _ _ _ e => (addFirst_inj e).2)
    (fun _ _ _ _ => rest_flip _)
  intro z
  constructor
  · rintro ⟨hz,ez⟩
    have e := addFirst_eta z
    rw [ez] at e
    exact ⟨z ∘ Fin.succ,(first_valid G ha _).mp (by rw [e]; exact hz),e⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(first_valid G ha _).mpr hx,addFirst_zero _ _⟩

theorem frozen_split (G : Line (k+(m+1))) {l r x : State (k+(m+1))}
    (h : ∀ j, j ≤ k+(m+1) → H j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j)
    (ex : Exit G ((0 : Fin (m+1)).natAdd k) (x ((0 : Fin (m+1)).natAdd k)))
    (lo : ∀ j : Fin (k+(m+1)), j.val < k → x j = r j)
    (hi : ∀ j : Fin (k+(m+1)), k < j.val → x j = l j) :
    ∃ w, Hamilton (frozen G ((0 : Fin (m+1)).natAdd k) (x ((0 : Fin (m+1)).natAdd k)))
      Flip x w := by
  let D := interval k (m+1)
  let i := D.hi 0
  let a := x i
  let Y := G.exterior D
  let l' := l ∘ D.hi
  let r' := r ∘ D.hi
  let F := fun y => (G.interior D y).Valid
  let left := l ∘ D.lo
  let right := r ∘ D.lo
  have ea : Exit Y 0 a := by
    refine ⟨ex.1,?_⟩
    change D.outside (G.head i a) = none
    rw [show G.head i a = none from ex.2]
    rfl
  have order := frozenFirst Y (l := l') (r := r') (ext_left G hl) (ext_right G hr)
    (fun _ => ne _) (h _ (by omega)) ea
  have rows : ∀ y, frozen Y 0 a y → Hamilton (F y) Flip right left := by
    intro y hy
    have exitY : Exit G ((0 : Fin (m+1)).natAdd k) (y 0) := by
      rw [hy.2]; exact ex
    have rt := int_right_inward G hr hy.1 0 exitY (fun b hb => False.elim (Nat.not_lt_zero _ hb))
    exact (to_full _ (h k (by omega)) (int_left G hl _) rt (fun _ => ne _)).rev Flip.symm
  obtain ⟨w,_,path⟩ := D.weave (F := F) (T := fun _ => True) order
    (fun y hy _ => rows y hy) ⟨left,trivial,rows _ order.ends.2⟩
    ⟨right,trivial,(rows _ order.ends.2).rev Flip.symm⟩
  have init : D.paste right (addFirst a (l' ∘ Fin.succ)) = x := by
    funext j
    rcases D.onto j with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [D.paste_lo]; exact (lo (D.lo j) (by simp [D])).symm
    · rw [D.paste_hi]
      cases j using Fin.cases with
      | zero => exact addFirst_zero _ _
      | succ j =>
        rw [addFirst_succ]
        exact (hi (D.hi j.succ) (by simp [D])).symm
  rw [init] at path
  refine ⟨_,path.congr ?_⟩
  intro z
  constructor
  · rintro ⟨y,⟨hy,eq⟩,u,hu,rfl⟩
    exact ⟨(G.pasted_valid D u y).mpr ⟨hy,hu⟩,(D.paste_hi u y 0).trans eq⟩
  · rintro ⟨hz,eq⟩
    have ok := (G.pasted_valid D (z ∘ D.lo) (z ∘ D.hi)).mp (by rw [D.paste_eta]; exact hz)
    exact ⟨_,⟨ok.1,eq⟩,_,ok.2,D.paste_eta _⟩

theorem frozen_path (G : Line n) {l r x : State n}
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ j, l j ≠ r j) {i : Fin n} (ex : Exit G i (x i))
    (lo : ∀ j : Fin n, j.val < i.val → x j = r j)
    (hi : ∀ j : Fin n, i.val < j.val → x j = l j) :
    ∃ w, Hamilton (frozen G i (x i)) Flip x w := by
  suffices ∀ k m, k+(m+1) = n → i.val = k → ∃ w, Hamilton (frozen G i (x i)) Flip x w from
    this i.val (n-(i.val+1)) (by omega) rfl
  intro k m e eq
  subst n
  have f : i = (0 : Fin (m+1)).natAdd k := Fin.ext (by simp [eq])
  subst i
  exact frozen_split G h hl hr ne ex (by simpa using lo) (by simpa using hi)

end Pivot.Line
