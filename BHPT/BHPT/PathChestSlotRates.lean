module
public import BHPT.PathChestSlotDraw

@[expose] public section

/-! Uniform physical retention before the D draw gives two-sided
score bounds for every frozen singleton, pair and empty menu.
No inference from average retention to pointwise rates is used. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary Wire Engine
variable {v g j : Nat} {S : Fin j → AtomTemplate v g}
  {G : Graph v} {z : BulkSite v g j → Rat} {α β : Rat}

structure RateBand (G : Graph v) (z : BulkSite v g j→Rat) (α β : Rat) : Prop where
  low : 0≤α
  high : 0≤β
  rates : ∀ e∈G.edges, α≤z (physicalToken j e) ∧ z (physicalToken j e)≤β

private theorem product_band {ι : Type} (A : List ι) (f : ι→Rat) (h : 0≤β)
    (pt : ∀ a∈A, 0≤f a ∧ f a≤β) :
    0≤(A.map f).prod ∧ (A.map f).prod≤β^A.length := by
  induction A with
  | nil => simp; decide
  | cons a L ih =>
    obtain ⟨lo,hi⟩ := pt a (by simp)
    obtain ⟨base,step⟩ := ih (fun x hx => pt x (List.mem_cons_of_mem a hx))
    rw [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ,Rat.mul_comm _ β]
    exact ⟨Rat.mul_nonneg lo base,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hi base)
      (Rat.mul_le_mul_of_nonneg_left step h)⟩

theorem menu_rates (S : Fin j → AtomTemplate v g) (B : RateBand G z α β)
    (good : Fin v→Bool) (Y : List (Fin v)) :
    ((PathMenu.eligible G (k:=0) (fun _ => good) 0 Y).length:Rat)*α^Y.length ≤
      (menu S G good Y).score z ∧
    (menu S G good Y).score z ≤
      ((PathMenu.eligible G (k:=0) (fun _ => good) 0 Y).length:Rat)*β^Y.length := by
  let A := PathMenu.eligible G (k:=0) (fun _ => good) 0 Y
  have edge (x) (hx : x∈A) (y) (hy : y∈Y) (ne : y≠x) :=
    B.rates _ (G.mem_edge_of_adj ne (G.adj_symm (((PathMenu.mem_eligible G _ 0 Y x).mp hx).2 y hy)))
  refine ⟨menu_score_lower S G good Y z B.low (fun x hx y hy n => (edge x hx y hy n).1),?_⟩
  unfold menu BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  rw [← rat_sum_const]
  apply rat_sum_map_le
  intro i hi
  rw [readFactors,rays,List.map_map]
  apply (product_band Y _ B.high _).2
  intro x hx
  have n := Graph.adj_ne (G.adj_symm (((PathMenu.mem_eligible G _ 0 Y i).mp hi).2 x hx))
  have u := edge i hi x hx n
  change 0≤value z i (spoke g j x id (fun h => h)) ∧ value z i (spoke g j x id (fun h => h))≤β
  simpa only [value,spoke,line,id_eq,dite_eq_left n] using And.intro (Rat.le_trans B.low u.1) u.2

end BHPT.PathCase.StageG
