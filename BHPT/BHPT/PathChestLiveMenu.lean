module
public import BHPT.PathCaseCProtectedMenu
public import BHPT.PathCaseFPrefix

@[expose] public section

/-! Stage F never calls a positive common-neighbour test at the
discarded odd label. Only the endpoints of this original request
and the guest's genuinely available slots can become earlier
neighbours of a free position. -/

namespace BHPT.PathCase
open SmallCore
variable {v : Nat}

namespace FPattern
variable (p : FPattern) (G : Graph v)

theorem select_supported (a : Fin 12→Fin v)
    (inj : ∀ x∈p.fixedList,∀ y∈p.fixedList,a x=a y→x=y)
    (free side : Fin v→Bool) (swap : Bool)
    (fixedSide : ∀ i∈p.fixedList,side (a i)=(p.side i != swap))
    (live : Fin v → Prop)
    (init : ∀ y∈p.fixedList, live (a y))
    (gate : ∀ x, free x=true → live x)
    (room : ∀ i∉p.fixedList,∀ Y : List (Fin v), Y.Nodup → Y.length≤2 → (∀ x∈Y, live x) →
      12 < (PathMenu.eligible G (p.legalFree free side swap) i Y).length) :
    ∃ R : Run G 11,
      (∀ i∈p.fixedList,R.site i=a i) ∧
      (∀ i∉p.fixedList,free (R.site i)=true) ∧
      (∀ i,side (R.site i)=(p.side i != swap)) := by
  classical
  let blocked := (List.finRange v).filter (fun x => decide (¬live x))
  have ok (x : Fin v) : x∉blocked ↔ live x := by simp [blocked]
  obtain ⟨R,x,y⟩ := PathMenu.realize_clean G (p.legalFree free side swap)
    blocked p.fixedList ((List.nodup_finRange _).filter _) (p.seed G a inj)
    (fun _ x h => (ok x).mpr (gate x (Bool.and_eq_true_iff.mp h).1))
    (fun _ _ z hz _ => (ok _).mpr (init z hz))
    (fun i hi Y dn yl good => room i hi Y dn yl (fun y hy => (ok _).mp (good y hy)))
  exact ⟨R,x,fun i h => (Bool.and_eq_true_iff.mp (y i h)).1,fun i => by
    by_cases h : i∈p.fixedList
    · rw [x i h]; exact fixedSide i h
    · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (y i h)).2⟩

namespace CorrectionMode
variable {s : Fin v→Bool} {a b u w : Fin v} (M : CorrectionMode s a b u w)

theorem install_supported (G : Graph v) (P Q : List (Fin v × Fin v))
    (free : Fin v→Bool) (A : a≠b) (B : a≠u) (C : a≠w) (D : b≠u) (E : b≠w) (F : u≠w)
    (live : Fin v → Prop) (ha : live a) (hb : live b) (hu : live u) (hw : live w)
    (gate : ∀ x,free x=true → live x)
    (room : ∀ i∉M.pattern.fixedList,∀ Y : List (Fin v),Y.Nodup→Y.length≤2 → (∀ x∈Y,live x) →
      12<(PathMenu.eligible G (M.pattern.legalFree free s (s u)) i Y).length) :
    ∃ R : Run G 11,
      R.site 0=M.start ∧ R.site 11=M.stop ∧ R.site M.pos=u ∧ R.site M.neg=w ∧
      (∀ i∉M.pattern.fixedList,free (R.site i)=true) ∧
      G.edges.Perm ((GraphRemainder G R.edges).edges++R.edges) ∧
      ∀ x,
        FDiscrepancy s (GraphRemainder G R.edges) P Q x =
          FDiscrepancy s G P ((a,b)::Q) x-(if x=u then 2 else if x=w then -2 else 0) := by
  have init (i) (hi : i∈M.pattern.fixedList) : live (M.fixedImage i) := by
    rcases (M.name i).mp hi with rfl|rfl|rfl|rfl
    · rw [M.at_start]; unfold start;split <;> assumption
    · rw [M.at_stop]; unfold stop;split <;> assumption
    · rw [M.at_pos]; exact hu
    · rw [M.at_neg]; exact hw
  obtain ⟨R,fix,Fr,word⟩ := M.pattern.select_supported G M.fixedImage
    (M.fixed_inj A B C D E F) free s (s u) M.fixed_sides live init gate room
  have q := M.pattern.endpoint_in_fixed
  have w := M.pattern.forced_in_fixed M.positive M.negative
  refine ⟨R,(fix 0 q.1).trans M.at_start,(fix 11 q.2).trans M.at_stop,
    (fix M.pos w.1).trans M.at_pos,(fix M.neg w.2).trans M.at_neg,Fr,R.exact_remove,?_⟩
  intro x
  have d := M.pattern.pays_correction s R (s u) word P Q M.positive M.negative x
  change FDiscrepancy s (GraphRemainder G R.edges) P Q x =
    FDiscrepancy s G P ((R.site 0,R.site 11)::Q) x -
      (if x=R.site M.pos then 2 else if x=R.site M.neg then -2 else 0) at d
  rwa [fix 0 q.1, fix 11 q.2, fix M.pos w.1, fix M.neg w.2, M.at_start,
    M.at_stop,M.at_pos,M.at_neg,M.request_same] at d

end CorrectionMode
end FPattern

def FProgram.visible {g t : Nat} (J : FProgram v g t) (i : Fin t) (x : Fin v) :=
  x = (J.ends i).1 ∨ x = (J.ends i).2 ∨ J.free (J.guest i) x = true

end BHPT.PathCase
