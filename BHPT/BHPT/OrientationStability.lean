module
public import BHPT.Orientation

@[expose] public section

namespace BHPT.Orientation

open Binary
variable {v : Nat}

def score (A : List (Arc v)) (f : Arc v → Nat) : Nat := (A.map f).sum

theorem score_append (A B : List (Arc v)) (f : Arc v → Nat) :
    score (A++B) f = score A f+score B f := by
  simp [score,List.map_append,List.sum_append]

theorem score_perm {A B : List (Arc v)} (p : A.Perm B) (f : Arc v → Nat) :
    score A f = score B f := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [score] at *; omega
  | swap a b L => simp [score,Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem score_incident (A : List (Arc v)) (x : Fin v) (w : Nat) :
    score A (fun e => if attached x e then w else 0) = w*incident A x := by
  induction A with
  | nil => simp [score,incident,count]
  | cons e A ih =>
    unfold score at *
    simp only [List.map_cons,List.sum_cons,ih,incident,cons_count,Nat.mul_add]
    cases attached x e <;> simp

/-- Any nonnegative fixed-denominator score affected only by flips at one
specified vertex changes by at most that vertex's touched-edge budget. The
score may distinguish the two directions of the same physical edge. -/
theorem Repair.local_score_stability {A : List (Arc v)} {D : Fin v → Nat} {H F : Nat}
    (R : Repair A D H F) (nd : A.Nodup) (x : Fin v) (f : Arc v → Nat) (w : Nat)
    (changeUp : ∀ e∈A, f e.swap ≤ f e+(if attached x e then w else 0))
    (changeDown : ∀ e∈A, f e ≤ f e.swap+(if attached x e then w else 0)) :
    score R.arcs f ≤ score A f+w*(H+2*F) ∧ score A f ≤ score R.arcs f+w*(H+2*F) := by
  have parted := score_perm (complement_partition nd R.changedOnce R.oldSubset) f
  rw [score_append] at parted
  have changed : score R.arcs f = score R.flipped (fun e => f e.swap) +
      score (complement A R.flipped) f := by
    rw [R.literal,score_append]
    simp [score,List.map_map,Function.comp_def]
  have up := DegreeLedger.sum_map_le R.flipped (fun e => f e.swap)
    (fun e => f e+(if attached x e then w else 0)) (fun e he => changeUp e (R.oldSubset he))
  have dn := DegreeLedger.sum_map_le R.flipped f
    (fun e => f e.swap+(if attached x e then w else 0)) (fun e he => changeDown e (R.oldSubset he))
  rw [Graph.sum_map_add] at up dn
  change score R.flipped (fun e => f e.swap) ≤ score R.flipped f +
    score R.flipped (fun e => if attached x e then w else 0) at up
  change score R.flipped f ≤ score R.flipped (fun e => f e.swap) +
    score R.flipped (fun e => if attached x e then w else 0) at dn
  rw [score_incident] at up dn
  have b := Nat.mul_le_mul_left w (R.touchBound x)
  exact ⟨by omega,by omega⟩

end BHPT.Orientation
