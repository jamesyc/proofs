module
public import BHPT.PathChestMixing

@[expose] public section

/-! The four fixed-name tests suffice even though a large cut may
include many rows: at most three partners of any row can share a
label. No five-name estimate involving a further demand is assumed. -/
namespace BHPT.PathCase
open SmallCore
variable {b j u : Nat}

theorem count_either {α : Type} (X : List α) (f g : α → Bool) :
    X.countP (fun x => f x || g x) ≤ X.countP f + X.countP g := by
  induction X with
  | nil => simp
  | cons a X ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons]
    cases f a <;> cases g a <;> simp <;> omega

def Triangle.meets (t r : Triangle b) : Bool :=
  (r == t) || ((r.x == t.y) || (r.y == t.x))

theorem Triangle.separated {t r : Triangle b} {X : List (Triangle b)}
    (xt : t ∈ X) (xr : r ∈ X) (xn : (X.map Triangle.x).Nodup)
    (yn : (X.map Triangle.y).Nodup) (h : t.meets r = false) :
    r.x ≠ t.x ∧ r.x ≠ t.y ∧ r.y ≠ t.x ∧ r.y ≠ t.y := by
  simp [meets] at h
  exact ⟨fun e => h.1 (key_injective xn xr xt e),h.2.1,h.2.2,
    fun e => h.1 (key_injective yn xr xt e)⟩

theorem Triangle.few (t : Triangle b) {X : List (Triangle b)}
    (xn : (X.map Triangle.x).Nodup) (yn : (X.map Triangle.y).Nodup) :
    X.countP t.meets ≤ 3 := by
  have a := count_le_one_on X Triangle.x xn t.x (fun r => r == t)
    (fun r _ e => congrArg Triangle.x (beq_iff_eq.mp e))
  have k := count_le_one_on X Triangle.x xn t.y (fun r => r.x == t.y)
    (fun _ _ e => beq_iff_eq.mp e)
  have l := count_le_one_on X Triangle.y yn t.x (fun r => r.y == t.x)
    (fun _ _ e => beq_iff_eq.mp e)
  have m := count_either X (fun r => r.x == t.y) (fun r => r.y == t.x)
  apply Nat.le_trans (count_either X (fun r => r == t)
    (fun r => (r.x == t.y) || (r.y == t.x)))
  omega

namespace Chest

/-- Guest-side conditions on all legitimate row patterns. No
physical triangle selection is mentioned in the hypotheses. -/
structure GuestTests (C : Chest b j) (u : Nat) where
  scale : ∀ z, Rect.Scale u (C.jobs z).length (List.finRange j).length
  row : ∀ t, 3900*u ≤ (C.jobs t.z).countP (C.compat t)
  unary : ∀ z t, (scale z).low ≤ (List.finRange j).countP (C.ready t)
  binary : ∀ z t r, r.x ≠ t.x → r.x ≠ t.y → r.y ≠ t.x → r.y ≠ t.y →
    Rect.overlap C.ready (List.finRange j) t r ≤ (scale z).joint

variable {C : Chest b j} {L : List (Triangle b)} {z : Fin b}

theorem col_index {Y : List (Fin j × Fin b)} (n : Y.Nodup) (s : Y ⊆ C.jobs z) :
    (Y.map Prod.fst).Nodup := by
  apply nodup_key n
  intro a ha b hb e
  exact Prod.ext e ((mem_jobs.mp (s ha)).2.trans (mem_jobs.mp (s hb)).2.symm)

theorem rect_count (C : Chest b j) (X : List (Triangle b)) (Y : List (Fin j × Fin b)) :
    (Rect.links C.ready X (Y.map Prod.fst)).length =
      (Rect.links C.compat X Y).length := by
  simp only [Rect.length,List.countP_eq_length_filter,List.filter_map,List.length_map]
  rfl

theorem GuestTests.conditions (G : C.GuestTests u) (P : C.Physical L)
    (columns : ∀ a ∈ C.jobs z,
      3900*u ≤ (fibre L z).countP (fun t => C.compat t a)) :
    Rect.Conditions C.compat (fibre L z) (C.jobs z) u := by
  refine ⟨?_,columns,?_⟩
  · intro t ht
    have k := G.row t
    rwa [(mem_fibre.mp ht).2] at k
  intro X Y xn yn sx sy hx hy
  have px : (X.map Triangle.x).Nodup :=
    nodup_key xn (fun _ ha _ hb e => key_injective (P.fibre_left z) (sx ha) (sx hb) e)
  have py : (X.map Triangle.y).Nodup :=
    nodup_key xn (fun _ ha _ hb e => key_injective (P.fibre_right z) (sx ha) (sx hb) e)
  rw [←rect_count,P.fibre_size z,←List.length_map (f:=Prod.fst) (as:=Y)]
  refine Rect.mixing (G.scale z) hx (by simpa using hy)
    (List.nodup_finRange j) (col_index yn sy) (fun _ _ => List.mem_finRange _)
    (fun t _ => G.unary z t) ?_
  intro t ht
  apply Rect.few_exceptions t.meets (t.few px py)
  intro r hr h
  obtain ⟨a,b,c,d⟩ := Triangle.separated ht hr px py h
  exact G.binary z t r a b c d

theorem GuestTests.room (G : C.GuestTests u) (P : C.Physical L)
    (columns : ∀ z a, a ∈ C.jobs z →
      3900*u ≤ (fibre L z).countP (fun t => C.compat t a))
    (z : Fin b) :
    ∃ n k, ∃ A : C.Net L z [] n k, CutRoom A.graph (2000*u) (2*(300*u)) := by
  obtain ⟨B⟩ := P.board z
  exact ⟨_,_,B.net P,B.room P u (G.conditions P (columns z))⟩

end Chest
end BHPT.PathCase
