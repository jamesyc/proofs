module
public import BHPT.AtomDecompUcard

@[expose] public section

/-! The statistical law on the original pins is unchanged by
sorting an individual test's coefficients. In particular different
tests may order their charges differently while acting on one
and the same outcome. -/
namespace BHPT.AtomPrep.PinSample.Meter
open Nibble Coins
variable {α : Type} [DecidableEq α]

theorem avg_tail {A : List α} (nd : A.Nodup) (f : α→Rat) {u : α} (m : u∈A) :
    avg (A.erase u) f=((A.length-1:Nat):Rat)⁻¹*
      (A.map (fun v => if v=u then 0 else f v)).sum := by
  rw [avg,List.length_erase_of_mem m,nd.erase_eq_filter,sum_filter_as_ite]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  by_cases t : v=u <;> simp [t]

theorem avg_interchange {A : List α} (nd : A.Nodup) (f : α→α→Rat) :
    avg A (fun u => avg (A.erase u) (f u)) =
    avg A (fun u => avg (A.erase u) (fun v => f v u)) := by
  have expand (s : α→α→Rat) :
      avg A (fun u => avg (A.erase u) (s u))=
      (A.length:Rat)⁻¹*(((A.length-1:Nat):Rat)⁻¹*
        (A.map fun u => (A.map fun v => if v=u then 0 else s u v).sum).sum) := by
    rw [avg,List.map_congr_left (fun u m => avg_tail nd (s u) m),rat_sum_map_scale]
  rw [expand f,expand (fun u v => f v u),rat_sum_map_swap]
  apply congrArg (((A.length:Rat)⁻¹)*·)
  apply congrArg ((((A.length-1:Nat):Rat)⁻¹)*·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  by_cases t : v=u
  · subst v; rfl
  · simp [t,Ne.symm t]

theorem front_two {A : List α} {n : Nat} (q : n+2≤A.length)
    (f : List α→Rat) :
    takeMean A (n+2) f=
      avg A (fun u => avg (A.erase u) (fun v =>
        takeMean ((A.erase u).erase v) n (fun L => f (u::v::L)))) := by
  rw [prefix_round _ _ _ (List.ne_nil_of_length_pos (by omega))]
  apply congrArg (((A.length:Rat)⁻¹)*·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro u m
  exact prefix_round _ _ _
    (List.ne_nil_of_length_pos (by rw [List.length_erase_of_mem m]; omega))

namespace Card

theorem swap {A : List α} (nd : A.Nodup) (w t : Card α) (W : List (Card α))
    (n : W.length+2≤A.length) (φ : Rat→Rat) :
    takeMean A (W.length+2) (fun L => φ (eval (w::t::W) L))=
    takeMean A (W.length+2) (fun L => φ (eval (t::w::W) L)) := by
  rw [front_two n,front_two n,avg_interchange nd]
  apply congrArg (avg A)
  funext u
  apply congrArg (avg (A.erase u))
  funext v
  rw [List.erase_comm v u]
  apply congrArg (takeMean _ _)
  funext L
  rw [eval_head,eval_head,eval_head,eval_head]
  congr 1
  grind

theorem uniform_cards {A : List α} (nd : A.Nodup) {L R : List (Card α)}
    (p : L.Perm R) (fit : R.length≤A.length) (φ : Rat→Rat) :
    takeMean A L.length (fun Q => φ (eval L Q)) =
      takeMean A R.length (fun Q => φ (eval R Q)) := by
  induction p generalizing A φ with
  | nil => rfl
  | @cons w L R p ih =>
    have h : A≠[] := fun e => by simp [e] at fit
    rw [List.length_cons,List.length_cons,prefix_round _ _ _ h,prefix_round _ _ _ h]
    apply congrArg (((A.length:Rat)⁻¹)*·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro u m
    simp only [eval_head]
    exact ih (nd.erase _) (by rw [List.length_erase_of_mem m]; simp at fit; omega)
      (fun x => φ (w.value u+x))
  | swap x y D => exact swap nd y x D fit φ
  | trans p q hp hq =>
    exact (hp nd (q.length_eq.symm ▸ fit) φ).trans (hq nd fit φ)

theorem sort_center {A : List α} (nd : A.Nodup) (W : List (Card α)) (fit : W.length≤A.length) :
    center A (sorted W)=center A W :=
  uniform_cards nd (perm W) fit (fun x => x)

end Card
end BHPT.AtomPrep.PinSample.Meter
