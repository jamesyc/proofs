module
public import BHPT.PathChestSideTotals

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

def edgeDiag (s : Fin v → Bool) (A : List (Edge v)) (z : Bool) :=
  (A.map fun e => EFlip.diagonal z (s e.low) (s e.high)).sum

def longDiag (J : FProgram v g t) (s : Fin v → Bool) (z : Bool) :=
  ((requestsOf J).map fun a => EFlip.diagonal z (s a.1) (s a.2)).sum

theorem side_physical (s : Fin v → Bool) (z : Bool) (A : List (Edge v)) :
    sideSum s (fun x => signedStock s x A) z =
      3*edgeDiag s A z + edgeDiag s A (!z) - A.length := by
  unfold signedStock edgeDiag
  induction A with
  | nil => simp [sideSum,empty_total]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [side_add,side_sign s z a.low a.high a.low_ne_high]
    omega

theorem side_long (s : Fin v → Bool) (z : Bool) (J : FProgram v g t) :
    sideSum s (fun x => signedJobs s x (requestsOf J)) z =
      3*longDiag J s z + longDiag J s (!z) - t := by
  have m : t = (List.finRange t).length := List.length_finRange.symm
  rw [show (t:Int)=((List.finRange t).length:Int) from congrArg Nat.cast m]
  unfold signedJobs longDiag requestsOf
  induction List.finRange t with
  | nil => simp [sideSum,empty_total]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [side_add,side_sign s z _ _ (J.apart a)]
    omega

theorem side_short (s : Fin v → Bool) (z : Bool) (A : List (Fin v × Fin v))
    (cross : ∀ a∈A, s a.1 ≠ s a.2) :
    sideSum s (fun x => (endIncidence x A : Int)) z = A.length := by
  induction A with
  | nil => simp [sideSum,endIncidence,empty_total]
  | cons a L ih =>
    have ne := cross a (by simp)
    have h := ih (fun a ha => cross a (List.mem_cons_of_mem _ ha))
    unfold endIncidence at h ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add]
    rw [side_add,side_add,h]
    have p (a : Fin v) : sideSum s (fun x => (point x a : Int)) z =
        if s a=z then 1 else 0 := by
      have eq : (fun x => (point x a : Int)) = (fun x => if x=a then (1:Int) else 0) := by
        funext x
        unfold point
        split <;> rfl
      rw [eq,side_one]
    rw [p,p]
    cases x : s a.1 <;> cases y : s a.2 <;> cases z <;> simp [x,y] at ne ⊢ <;> omega

end BHPT.PathCase.StageG
