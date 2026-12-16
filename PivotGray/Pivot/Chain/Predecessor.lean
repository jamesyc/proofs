module
public import Pivot.Chain.Contraction

/-! # Selecting the terminal for prefix promotion -/
@[expose] public section
namespace Pivot.Line
variable {n : Nat}

theorem predecessor (C : Chain n) (hn : 2 < n) (h : ∀ j, j < n → H j)
    (s : C.Simple) (noExit : ¬ InternalExit C.net)
    (noBinary : ∀ i, i.val = 0 ∨ i.val+1=n → ¬ Binary C.net C.left C.right i)
    (failed : ¬ Hamilton C.Valid Flip C.left C.right) :
    ∃ D : Chain n, D.Simple ∧ ¬ InternalExit D.net ∧
      ¬ Binary D.net D.left D.right ⟨0,by omega⟩ ∧
      (∀ i, i.val+1=n → ∀ a ∈ D.labels i, D.head i a ≠ some ⟨0,by omega⟩) ∧
      (∃ i, 1<i.val ∧ ∃ a ∈ D.labels i, D.head i a = some ⟨0,by omega⟩) ∧
      ¬ Hamilton D.Valid Flip D.left D.right := by
  match n with
  | 0 | 1 => omega
  | k + 2 =>
    have hk : 0 < k := by omega
    let t := Fin.last (k+1)
    have select : ∀ D : Chain (k+2), D.Simple → ¬ InternalExit D.net →
        ¬ Binary D.net D.left D.right 0 →
        (∀ a ∈ D.labels t, D.head t a ≠ some 0) →
        ¬ Hamilton D.Valid Flip D.left D.right →
        (D.Simple ∧ ¬ InternalExit D.net ∧
          ¬ Binary D.net D.left D.right 0 ∧
          (∀ i, i.val+1=k+2 → ∀ a ∈ D.labels i, D.head i a ≠ some 0) ∧
          (∃ i, 1<i.val ∧ ∃ a ∈ D.labels i, D.head i a = some 0) ∧
          ¬ Hamilton D.Valid Flip D.left D.right) := by
      intro D simpD noD extra endD failD
      refine ⟨simpD,noD,extra,?_,?_,failD⟩
      · intro i hi
        have e : i = t := Fin.ext (by simp [t]; omega)
        subst i; exact endD
      · apply Classical.byContradiction
        intro none
        exact failD (Fold.noIncoming D hk simpD (h _ (by omega)) extra
          (fun i hi a ma he => none ⟨i,hi,a,ma,he⟩))
    by_cases back : ∃ b ∈ C.labels t, C.head t b = some 0
    · obtain ⟨b,mb,hb⟩ := back
      have front : ∀ a ∈ C.labels 0, C.head 0 a ≠ some t := by
        intro a ma ha
        apply failed
        exact mutualJump C.net (by omega) (fun j hj => h j (by omega))
          (fun i => ⟨C.left_mem i,C.head_left i⟩) (fun i => ⟨C.right_mem i,C.head_right i⟩)
          C.diff (onlyEnds C (by omega) s noExit) ma ha mb hb
      refine ⟨reverseC C,select _ (reverse_simple C s) (reverse_noExit C.net noExit) ?_ ?_ ?_⟩
      · intro bin
        have bm := binary_mirror (mirror C.net) (l := reflect C.right) (r := reflect C.left) bin
        rw [mirror_twice,reflect_twice,reflect_twice,reflectFirst] at bm
        exact noBinary t (.inr rfl) bm
      · intro a ma he
        change a ∈ C.labels t.rev at ma
        change (C.head t.rev a).map Fin.rev = some 0 at he
        have eq := congrArg (Option.map Fin.rev) he
        apply front a (by simpa [t] using ma)
        simpa [t,Option.map_map,Function.comp_def] using eq
      · intro p
        apply failed
        have q := mirror_path C.net (x := reflect C.left) (y := reflect C.right) (p.rev Flip.symm)
        rw [reflect_twice,reflect_twice] at q
        exact q
    · exact ⟨C,select C s noExit (noBinary 0 (.inl rfl))
        (fun a ma e => back ⟨a,ma,e⟩) failed⟩

end Pivot.Line

namespace Pivot
open Line

/-- The prefix restriction rules out all three-position counterexamples.
This proof uses no enumeration of augmentations. -/
theorem line_three : H 3 := by
  apply Chain.simple_reduction
  intro C s
  apply Classical.byContradiction
  intro fail
  have h : ∀ j, j < 3 → H j := fun j hj => small_line j (by omega)
  have no := fun he => fail (internal_exit C h he)
  obtain ⟨D,_,_,_,last,⟨i,hi,a,ma,ha⟩,_⟩ :=
    predecessor C (by omega) h s no
      (fun i e b => fail (binary C (by omega) h ⟨i,e,b⟩)) fail
  exact last i (by omega) a ma ha

end Pivot
