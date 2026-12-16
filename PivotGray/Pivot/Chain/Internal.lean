module
public import Pivot.Chain.Reset

/-!
# Genuine internal exits

An internal exit gives two row-independent ports in the initial block.
All rows except the last are traversed by alternation. On the last row
the former boundary step has become a second exit, so the two-rail
construction repairs the parity of the exterior path.
-/
@[expose] public section
namespace Pivot.Line

variable {k m n : Nat}

/-- The two pure-right states using distinct terminal exits are compatible
endpoints, independently of the number of other options at the terminal. -/
theorem double_right (G : Line (k+1)) {l r : State (k+1)} {e : Nat}
    (h : H k) (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    (exit : Exit G (Fin.last k) e) (diff : e ≠ r (Fin.last k)) :
    Hamilton G.Valid Flip (addLast (r ∘ Fin.castAdd 1) e) r := by
  let D := interval k 1
  let a := r (Fin.last k)
  have ha : Exit G (Fin.last k) a :=
    ⟨(hr _).1,(hr _).2.trans (by simp [rightHead])⟩
  have eq : r ∘ Fin.natAdd k = (fun _ : Fin 1 => a) := by
    funext j
    have ej : j = 0 := by omega
    subst j; rfl
  let F := G.interior D (r ∘ Fin.natAdd k)
  have hv : ∀ x, G.Valid (addLast x a) ↔ F.Valid x := by
    intro x
    unfold F
    rw [eq]
    exact tail_valid G ha x
  have rows := (to_full F h (int_left G hl _) (int_right_final G hr (by decide))
    (fun i => ne _)).rev Flip.symm
  have all : ∀ x c, G.Valid (addLast x c) → F.Valid x :=
    fun x _ hx => (hv x).mp (replaceLast_exit G hx ha)
  have both : ∀ x, F.Valid x → e ∈ options G x ∧ a ∈ options G x := by
    intro x hx
    have v := (hv x).mpr hx
    exact ⟨(mem_options G).mpr (replaceLast_exit G v exit),(mem_options G).mpr v⟩
  have rails := rows.optionalRailsWalk Flip.symm (options G) diff both (by
    intro x _ c hc _ _
    obtain ⟨ys,hs,hd,tl,sub⟩ := reset_walk G hl x c ((mem_options G).mp hc)
    exact ⟨ys,hs,hd,tl,fun y hy => ⟨all y c (sub y hy),(mem_options G).mpr (sub y hy)⟩⟩)
  have res := tail_map G rails all
  rw [addLast_eta] at res
  exact res

/-- Two exits in the last projected row of a split line. -/
theorem double_turn (G : Line k) {l : State k} {r : State (k+m)} {e : Nat}
    (h : ∀ j, j < k → H j) (hk : 0 < k)
    (hl : Left G l) (hr : Right G (r ∘ Fin.castAdd m))
    (ne : ∀ i, l i ≠ r (i.castAdd m))
    (exit : Exit G (lastPos k hk) e) (diff : e ≠ r ((lastPos k hk).castAdd m)) :
    Hamilton G.Valid Flip (turn (k := k) (m := m) r e) (r ∘ Fin.castAdd m) := by
  cases k with
  | zero => omega
  | succ k =>
    have ep : lastPos (k+1) hk = Fin.last k := rfl
    rw [ep] at exit diff
    let t : State (k+1) := r ∘ Fin.castAdd m
    have ht : turn (k := k+1) (m := m) r e = addLast (t ∘ Fin.castAdd 1) e := by
      funext i
      cases i using Fin.addCases with
      | left j =>
        simp only [turn,Fin.val_castAdd,addLast_low,Function.comp_apply,t]
        exact ite_eq_right (by omega)
      | right j =>
        have ej : j = 0 := by omega
        subst j
        change turn _ e (Fin.last k) = addLast _ e (Fin.last k)
        simp [turn]
    rw [ht]
    exact double_right G (h k (by omega)) hl hr ne exit diff

theorem split_exit (G : Line (k+m)) {l r : State (k+m)} {e : Nat}
    (h : ∀ j, j < k+m → H j) (hk : 1 < k) (hm : 0 < m)
    (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i)
    (exit : Exit G ((lastPos k (by omega)).castAdd m) e) :
    Hamilton G.Valid Flip l r := by
  let D := interval k m
  let p := lastPos k (by omega)
  let u : State k := l ∘ D.lo
  let v : State k := r ∘ D.lo
  let t : State k := turn (k := k) (m := m) r e
  let y : State m := r ∘ D.hi
  let F := G.interior D y
  have hx : Exit F p e := by
    refine ⟨exit.1,?_⟩
    change D.resolve _ (G.head (p.castAdd m) e) = none
    rw [exit.2,Split.resolve_none]
  have diff : e ≠ v p := by
    intro he
    have g := exit.2
    change e = r (p.castAdd m) at he
    change G.head (p.castAdd m) e = none at g
    rw [he,(hr _).2,right_lo_last p (lastPos_spec _) hm] at g
    contradiction
  have out := to_full (G.exterior D) (h m (by omega)) (ext_left G hl)
    (ext_right G hr) (fun i => ne _)
  have regular : ∀ j : State m, Hamilton (G.interior D j).Valid Flip u t :=
    fun j => full _ (h k (by omega)) hk (int_left G hl j)
      (int_right_exit G (fun i _ => hr i) (by omega) exit j)
  have L : Hamilton F.Valid Flip u v :=
    full F (h k (by omega)) hk (int_left G hl _) (int_right_final G hr hm)
  have E : Hamilton F.Valid Flip t v :=
    double_turn F (fun j hj => h j (by omega)) (by omega)
      (int_left G hl _) (int_right_final G hr hm) (fun i => ne _) hx diff
  obtain ⟨w,hw,hp⟩ := G.weave D (T := fun w => w = v) out (fun j _ _ => regular j)
    ⟨v,rfl,L⟩ ⟨v,rfl,E⟩
  change w = v at hw
  rw [hw] at hp
  change Hamilton G.Valid Flip (D.paste (l ∘ D.lo) (l ∘ D.hi)) (D.paste (r ∘ D.lo) (r ∘ D.hi)) at hp
  rwa [D.paste_eta,D.paste_eta] at hp

theorem internal_exit (C : Chain n) (h : ∀ j, j < n → H j)
    (ex : InternalExit C.net) : Hamilton C.Valid Flip C.left C.right := by
  obtain ⟨i,hi,hi',e,he⟩ := ex
  have aux : ∀ k m, k + m = n → 1 < k → 0 < m → i.val+1 = k →
      Hamilton C.Valid Flip C.left C.right := by
    intro k m hn hk hm heq
    subst n
    have ei : i = (lastPos k (by omega)).castAdd m := by
      apply Fin.ext
      simp only [Fin.val_castAdd,lastPos]
      omega
    rw [ei] at he
    exact split_exit C.net h hk hm (fun j => ⟨C.left_mem j,C.head_left j⟩)
      (fun j => ⟨C.right_mem j,C.head_right j⟩) C.diff he
  let k := i.val+1
  let m := n-k
  have eq : k + m = n := by unfold m k; omega
  exact aux k m eq (by unfold k; omega) (by unfold m k; omega) rfl

end Pivot.Line
