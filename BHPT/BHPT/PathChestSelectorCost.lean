module
public import BHPT.PathChestSelectors

@[expose] public section

/-! A current-layer polynomial budget with spare room for
first-layer observations on individual guests. -/
namespace BHPT.PathCase.Engine.Round
open Vacancy
variable {b : Nat} {v : Data b} {n : Nat}

theorem sides_cost (big : 10 ≤ (domain v).length) :
    (sites (domain v)).length + 1 ≤ (domain v).length^2 := by
  rw [site_size,Nat.pow_two]
  have := Nat.mul_le_mul_right (domain v).length big
  omega

theorem samples_cost (Z) (big : 10 ≤ (domain v).length) :
    (samples v Z).length ≤ (domain v).length^6 := by
  rw [samples,List.length_append,List.length_map,grid_size]
  have c := Nat.le_trans (ShortWords.cardinal (sites (domain v)) 2)
    (Nat.pow_le_pow_left (sides_cost big) _)
  rw [←Nat.pow_mul,show 2*2=4 by decide] at c
  have d := Nat.mul_le_mul_left ((domain v).length^4) (Nat.pow_le_pow_left big 2)
  have e : 1 ≤ (domain v).length^4 := Nat.one_le_pow _ _ (by omega)
  rw [show (domain v).length^6=(domain v).length^4*(domain v).length^2 from Nat.pow_add _ 4 2]
  change 3+3*_ ≤ _
  omega

theorem stars_cost (Z) (big : 10 ≤ (domain v).length) :
    (all_stars v Z).length ≤ (domain v).length^9 := by
  rw [all_stars,List.length_map,grid_size,grid_size]
  have h := sides_cost big
  have q : (sites (domain v)).length ≤ (domain v).length^2 := by omega
  have e : colours.length ≤ (domain v).length := Nat.le_trans (by decide) big
  have p := Nat.mul_le_mul e (Nat.mul_le_mul q (samples_cost Z big))
  rw [←Nat.pow_add,Nat.mul_comm (domain v).length ((domain v).length^_),←Nat.pow_succ] at p
  exact p

theorem forks_cost (big : 10 ≤ (domain v).length) :
    (all_forks v).length ≤ (domain v).length^9 := by
  rw [all_forks,List.length_map,grid_size,grid_size]
  have h := sides_cost big
  have q : (sites (domain v)).length ≤ (domain v).length^2 := by omega
  have e : colours.length ≤ (domain v).length := Nat.le_trans (by decide) big
  have p := Nat.mul_le_mul e (Nat.mul_le_mul q q)
  rw [←Nat.pow_add,Nat.mul_comm (domain v).length ((domain v).length^_),←Nat.pow_succ] at p
  exact Nat.le_trans p (Nat.pow_le_pow_right (by omega) (by decide))

theorem list_cost (Z) (big : 10 ≤ (domain v).length)
    {menus : List (Check b)} (extra : menus.length ≤ (domain v).length^9) :
    (all_stars v Z ++ all_forks v ++ menus).length ≤ (domain v).length^10 := by
  rw [List.length_append,List.length_append,
    show (domain v).length^10=(domain v).length^9*(domain v).length from Nat.pow_succ ..]
  have a := Nat.mul_le_mul_left ((domain v).length^9) big
  have p := stars_cost Z big
  have q := forks_cost big
  omega

end BHPT.PathCase.Engine.Round
