module
public import BHPT.PathChestBridgeUnit

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear
variable {b k n u a : Nat} {p w r : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  

/-! Masking the actual square matrix deletes at most the smaller
bank on each cut. This permits an adaptive set of forbidden inner
arcs, rather than a uniform deletion process. -/

def limitedRows (keep : Fin b → Fin b → Bool) (L K : List (Fin b)) (cost : Nat) :=
  ∀ x ∈ L, K.countP (fun y => !keep x y) ≤ cost

def limitedCols (keep : Fin b → Fin b → Bool) (L K : List (Fin b)) (cost : Nat) :=
  limitedRows (fun y x => keep x y) K L cost

def survives (M keep : Fin b → Fin b → Bool) :=
  fun x y => M x y && keep x y

def roomFor (M : Fin b → Fin b → Bool) (L K : List (Fin b)) (d : Nat) :=
  ∀ X Y, X.Nodup → Y.Nodup → X ⊆ L → Y ⊆ K →
    ∀ a, X.length+Y.length=L.length+a → 0 < a →
    d*a ≤ (Rect.links M X Y).length

theorem restriction_sub {X : List (Fin b)} (n : X.Nodup) (s : X ⊆ L) (f : Fin b → Bool) :
    X.countP f ≤ L.countP f := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  exact List.Nodup.length_le_of_subset (n.filter _) (List.filter_subset f s)

theorem loss_row {X Y : List (Fin b)} (s : X ⊆ L) (t : Y ⊆ K) (n : Y.Nodup)
    {keep : Fin b → Fin b → Bool} (lim : limitedRows keep L K a) :
    (Rect.links M X Y).length ≤ (Rect.links (survives M keep) X Y).length +
      a*X.length := by
  rw [Rect.length,Rect.length,←SmallCore.mass_const,←SmallCore.mass_add]
  apply DegreeLedger.sum_map_le
  intro x hx
  calc
    _ ≤ Y.countP (fun y => survives M keep x y || !keep x y) := by
      apply List.countP_mono_left
      intro y _ e
      cases g : keep x y <;> simp [survives,e,g]
    _ ≤ _ := Nat.le_trans (count_either Y _ _) (Nat.add_le_add_left
      (Nat.le_trans (restriction_sub n t _) (lim _ (s hx))) _)

theorem survive_room (h : Rect.Conditions M L K u) (l : L.Nodup) (c : K.Nodup)
    (eq : L.length = K.length) {keep : Fin b → Fin b → Bool}
    (rows : limitedRows keep L K (2*(300*u)))
    (cols : limitedCols keep L K (2*(300*u))) :
    roomFor (survives M keep) L K (2000*u) := by
  intro X Y xn yn s t d size pos
  have q := Rect.room l c eq h _ _ xn yn s t d size pos
  by_cases b : X.length ≤ Y.length
  · have a := loss_row (M:=M) s t yn rows
    rw [Nat.min_eq_left b] at q
    omega
  · have a := loss_row (M:=fun y x => M x y) t s xn cols
    rw [Nat.min_eq_right (by omega : Y.length ≤ X.length)] at q
    rw [Rect.transpose] at q ⊢
    change (Rect.links (fun y x => M x y) Y X).length ≤
      (Rect.links (fun y x => survives M keep x y) Y X).length + _ at a
    omega

end BHPT.PathCase.Engine.Clear
