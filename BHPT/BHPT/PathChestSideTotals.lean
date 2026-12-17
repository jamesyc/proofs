module
public import BHPT.PathChestEndpointSigns

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

theorem empty_total {α : Type} (L : List α) :
    (L.map fun _ => (0:Int)).sum = 0 := by
  induction L <;> simp_all

theorem side_add (s : Fin v → Bool) (z : Bool) (f g : Fin v → Int) :
    sideSum s (fun x => f x + g x) z = sideSum s f z + sideSum s g z := by
  unfold sideSum
  induction sideList s z with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons];omega

theorem side_sub (s : Fin v → Bool) (z : Bool) (f g : Fin v → Int) :
    sideSum s (fun x => f x - g x) z = sideSum s f z - sideSum s g z := by
  unfold sideSum
  induction sideList s z with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons];omega

theorem side_one (s : Fin v → Bool) (z : Bool) (a : Fin v) (c : Int) :
    sideSum s (fun x => if x=a then c else 0) z = if s a=z then c else 0 := by
  have q (U : List (Fin v)) (nd : U.Nodup) :
      (U.map (fun x => if x=a then c else (0:Int))).sum = if a∈U then c else 0 := by
    induction U with
    | nil => simp
    | cons b U ih =>
      obtain ⟨out,d⟩ := List.nodup_cons.mp nd
      by_cases e : b=a
      · subst b; simp [ih d,out]
      · simp [ih d,e,Ne.symm e]
  unfold sideSum
  rw [q (sideList s z) ((List.nodup_finRange _).filter _)]
  simp

theorem side_sign (s : Fin v → Bool) (z : Bool) (a b : Fin v) (ne : a≠b) :
    sideSum s (fun x => signedEndpoints s x a b) z =
      3*EFlip.diagonal z (s a) (s b) + EFlip.diagonal (!z) (s a) (s b) - 1 := by
  let c : Int := if s a=s b then 1 else -1
  have e : (fun x => signedEndpoints s x a b) =
      (fun x => (if x=a then c else 0) + (if x=b then c else 0)) := by
    funext x
    by_cases p : x=a
    · subst x; simp [signedEndpoints,c,ne]
    · simp [signedEndpoints,p,c]
  rw [e,side_add,side_one,side_one]
  unfold c
  cases h : s a <;> cases j : s b <;> cases z <;> decide

end BHPT.PathCase.StageG
