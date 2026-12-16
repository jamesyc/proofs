module
public import Pivot.Chain.FrozenRows
public import Pivot.Chain.Criterion

/-! # Prescribing both inward states

Here Lemma 3.3 is strengthened: the same-position case allows forward
jumps. Use the projected prefix in each row of the frozen sheet.
-/
@[expose] public section
namespace Pivot.Line
variable {n : Nat} (G : Line n) {l r x y : State n}

theorem inward_ordered (h : ∀ j, j ≤ n → H j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    {i j : Fin n} (ix : Exit G i (x i))
    (lx : ∀ t : Fin n, t.val < i.val → x t = r t)
    (rx : ∀ t : Fin n, i.val < t.val → x t = l t)
    (iy : Exit G j (y j))
    (ly : ∀ t : Fin n, t.val < j.val → y t = r t)
    (ry : ∀ t : Fin n, j.val < t.val → y t = l t)
    (diff : x ≠ y) (le : i.val ≤ j.val) :
    Hamilton G.Valid Flip x y := by
  by_cases zero : i.val = 0
  · have hx : Left G x := by
      intro t
      by_cases ti : t = i
      · subst t
        exact ⟨ix.1,ix.2.trans (by simp [leftHead,zero])⟩
      · rw [rx t (by omega)]
        exact hl t
    by_cases single : n = 1
    · have same : ∀ q : Fin n, q = j := fun q => Fin.ext (by omega)
      have yr : Right G y := by
        intro q
        rw [same q]
        exact ⟨iy.1,iy.2.trans (by simp [rightHead,single])⟩
      exact to_full G (h n (Nat.le_refl _)) hx yr (fun q e =>
        diff (funext fun a => by rw [show a = q from (same a).trans (same q).symm,e]))
    have nh : ∀ t, x t ≠ r t := by
      intro t eq
      have h' := (hx t).2
      rw [eq,(hr t).2] at h'
      exact left_right_ne (by omega) h'.symm
    have ip : Inward G x r y := ⟨j,iy,ly,fun q hq => (ry q hq).trans (rx q (by omega)).symm⟩
    exact start_inward G h hx hr nh ip diff
  by_cases e : i.val = j.val
  · have ij := Fin.ext e
    subst j
    by_cases last : i.val+1 = n
    · have hy : Right G y := by
        intro q
        by_cases qi : q = i
        · subst q
          exact ⟨iy.1,iy.2.trans (by simp [rightHead,last])⟩
        · rw [ly q (by omega)]; exact hr q
      have ny : ∀ t, l t ≠ y t := by
        intro t eq
        have h' := (hl t).2
        rw [eq,(hy t).2] at h'
        exact left_right_ne (by omega) h'.symm
      have ip : Inward G l y x :=
        ⟨i,ix,fun q hq => (lx q hq).trans (ly q hq).symm,rx⟩
      exact inward_end G h hl hy ny ip diff
    · have eq : ∀ q, q ≠ i → x q = y q := by
        intro q qi
        by_cases lt : q.val < i.val
        · exact (lx _ lt).trans (ly _ lt).symm
        · exact (rx _ (by omega)).trans (ry _ (by omega)).symm
      have nd : x i ≠ y i := by
        intro h'
        exact diff (funext fun t => if e : t = i then by rw [e,h'] else eq _ e)
      obtain ⟨w,p⟩ := frozen_path G h hl hr ne ix lx rx
      have path := above_return G hl hr ne (by omega) (by omega) ix iy nd p
      rw [set_eq eq] at path
      exact path
  have aux : ∀ k m, k + m = n → k = i.val+1 → Hamilton G.Valid Flip x y := by
    intro k m eq ki
    subst n
    have hk : 1 < k := by omega
    let t : Fin m := ⟨j.val-k,by omega⟩
    have jt : j = t.natAdd k := Fin.ext (by simp [t]; omega)
    have ip : i = (lastPos k (by omega)).castAdd m :=
      Fin.ext (by simp [lastPos]; omega)
    apply ordered_inward_split G h hl hr ne hk t
    · rw [← ip]; exact ix
    · exact fun q hq => lx _ (by omega)
    · exact fun q hq => rx _ (by omega)
    · rw [← jt]; exact iy
    · exact fun q hq => ly _ (by simp only [t] at hq; omega)
    · exact fun q hq => ry _ (by simp only [t] at hq; omega)
  exact aux (i.val+1) (n-(i.val+1)) (by omega) rfl

theorem inward_any_pair (h : ∀ j, j ≤ n → H j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    (ip : Inward G l r x) (iq : Inward G l r y)
    (diff : x ≠ y) : Hamilton G.Valid Flip x y := by
  obtain ⟨i,ix,lx,rx⟩ := ip
  obtain ⟨j,iy,ly,ry⟩ := iq
  by_cases le : i.val ≤ j.val
  · exact inward_ordered G h hl hr ne ix lx rx iy ly ry diff le
  · exact (inward_ordered G h hl hr ne iy ly ry ix lx rx (Ne.symm diff) (by omega)).rev Flip.symm

theorem inward_pair (G : Line n) {l r p q : State n} (_hn : 0 < n)
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (_nj : ¬ HasJump G)
    (ip : Inward G l r p) (iq : Inward G l r q)
    (diff : p ≠ q) : Hamilton G.Valid Flip p q :=
  inward_any_pair G h hl hr ne ip iq diff

end Pivot.Line
