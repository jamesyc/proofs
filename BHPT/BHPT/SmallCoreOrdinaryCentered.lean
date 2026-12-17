module
public import BHPT.SmallCoreOrdinaryPrices
public import BHPT.SmallCoreForestMoment

@[expose] public section

/-! Large-anchor branch of the ordinary contact proof. The protected
roster uses its product prices; unprotected rows instead use the
centered finite second moment on the very same adaptive run. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun

namespace ForestRun

def centeredPrice (β : Rat) (M S limit : Nat) : Rat :=
  let t := ((limit/2+1 : Nat):Rat)-β*(S:Rat)
  (t*t)⁻¹*(4*β*(M:Rat)*(S:Rat))

/-- Union pointwise; the two counts may have arbitrary dependence. -/
private theorem pair_indicator (limit x y : Nat) :
    Coins.indicator (decide (limit<x+y)) ≤
    Coins.indicator (decide (limit/2+1≤x))+Coins.indicator (decide (limit/2+1≤y)) := by
  have nonneg (b : Bool) : 0≤Coins.indicator b := by cases b <;> decide
  by_cases heavy : limit<x+y
  · rw [show decide (limit<x+y)=true from decide_eq_true heavy]
    by_cases left : limit/2+1≤x
    · have positive := nonneg (decide (limit/2+1≤y))
      rw [show decide (limit/2+1≤x)=true from decide_eq_true left]
      change 1≤1+Coins.indicator (decide (limit/2+1≤y))
      grind
    · have right : limit/2+1≤y := by omega
      have positive := nonneg (decide (limit/2+1≤x))
      rw [show decide (limit/2+1≤y)=true from decide_eq_true right]
      change 1≤Coins.indicator (decide (limit/2+1≤x))+1
      grind
  · rw [show decide (limit<x+y)=false from decide_eq_false heavy]
    exact Rat.add_nonneg (nonneg _) (nonneg _)

/-- Two endpoint failures counted against the centered variance bound.
The maximum jump M, not the number of vertices, appears in the numerator. -/
theorem paired_centered_tail (R : ForestRun w n) (A B : List (Fin w)) (W : List Nat)
    (weights : W.length=n) (floor : Nat) (floorPos : 0<floor) (size : R.enough floor)
    (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (aβ : (A.length:Rat)/(floor:Rat)≤β) (bβ : (B.length:Rat)/(floor:Rat)≤β)
    (M : Nat) (top : ∀ b∈W,b≤M) (limit : Nat)
    (slack : 0<((limit/2+1 : Nat):Rat)-β*(W.sum:Rat)) :
    R.mean (fun tr => Coins.indicator
      (decide (limit<weightedHits A W tr+weightedHits B W tr))) ≤ centeredPrice β M W.sum limit := by
  let k := limit/2+1
  let t := (k:Rat)-β*(W.sum:Rat)
  let a (tr : List (Fin w)) := Coins.indicator (decide (k≤weightedHits A W tr))
  let b (tr : List (Fin w)) := Coins.indicator (decide (k≤weightedHits B W tr))
  have union := mean_mono R _ (fun tr => a tr+b tr) (fun tr _ =>
    pair_indicator limit (weightedHits A W tr) (weightedHits B W tr))
  rw [mean_add] at union
  have tt : 0<t*t := Rat.mul_pos slack slack
  have h := Rat.mul_le_mul_of_nonneg_left union (Rat.le_of_lt tt)
  rw [Rat.mul_add] at h
  have aa : (t*t)*R.mean a≤2*β*(M:Rat)*(W.sum:Rat) :=
    weighted_second_tail R A W weights floor floorPos size β β0 β1 aβ M top k (Rat.le_of_lt slack)
  have bb : (t*t)*R.mean b≤2*β*(M:Rat)*(W.sum:Rat) :=
    weighted_second_tail R B W weights floor floorPos size β β0 β1 bβ M top k (Rat.le_of_lt slack)
  have sum := Rat.le_trans (Rat.add_le_add_right.mpr aa) (Rat.add_le_add_left.mpr bb)
  have spent := Rat.le_trans h sum
  have price := Rat.mul_le_mul_of_nonneg_left spent (Rat.le_of_lt (Rat.inv_pos.mpr tt))
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt tt),Rat.one_mul] at price
  have eq : 2*β*(M:Rat)*(W.sum:Rat)+2*β*(M:Rat)*(W.sum:Rat)=4*β*(M:Rat)*(W.sum:Rat) := by grind
  rw [eq] at price
  exact price

end ForestRun

private theorem sum_cap_rat (L : List α) (f : α→Rat) (c : Rat) (le : ∀ x∈L,f x≤c) :
    (L.map f).sum≤(L.length:Rat)*c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.add_mul]
    have la := le a List.mem_cons_self
    have lb := ih (fun x hx => le x (List.mem_cons_of_mem _ hx))
    grind

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

private theorem exists_max_mem (L : List α) (f : α→Nat) (h : L≠[]) :
    ∃ x∈L,∀ y∈L,f y≤f x := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases empty : L=[]
    · subst L
      exact ⟨x,List.mem_cons_self,by simp⟩
    · obtain ⟨z,hz,max⟩ := ih empty
      by_cases h : f x≤f z
      · refine ⟨z,List.mem_cons_of_mem _ hz,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hL
        · exact h
        · exact max _ hL
      · refine ⟨x,List.mem_cons_self,fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hL
        · exact Nat.le_refl _
        · exact Nat.le_trans (max y hL) (by omega)

/-- A maximizing actual low anchor supplies exactly h₀ protected
slots, bounds every ordinary jump by h₀, and bounds each other
protected jump by one. -/
theorem choose_anchor (L : List (Fin G.order)) (nonempty : L≠[])
    (low : ∀ x∈L,x∈S.outside) :
    ∃ anchor∈L,
      (∀ x∈L, contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length) ∧
      (∀ x∈L, x≠anchor → contactCount G (vertices (anchorSlots G S.slots anchor)) x≤1) := by
  obtain ⟨a,ha,top⟩ := exists_max_mem L (contactCount G (vertices S.slots)) nonempty
  refine ⟨a,ha,fun x hx => ?_,fun x hx ne => ?_⟩
  · rw [anchorSlots_count G S.slots a (fun e he => (slot_edges_orig G S.induced he).1)]
    exact top x hx
  · exact protected_weight_one G S.induced a x
      (fun e he ea => S.outside_not_slot a (low a ha) (mem_vertices.mpr ⟨e,he,ea⟩))
      (fun e he ex => S.outside_not_slot x (low x hx) (mem_vertices.mpr ⟨e,he,ex⟩)) ne

theorem centered_row_bound (forest : List (Fin G.order)) (miss : Fin w→List (Fin w))
    (R : List (Edge w)) (run : ForestRun w forest.length) (floor : Nat) (floorPos : 0<floor)
    (enough : run.enough floor) (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (maxJump limit : Nat)
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤maxJump)
    (slack : 0<((limit/2+1 : Nat):Rat)-β*(((forest.map (contactCount G (vertices S.slots))).sum):Rat)) :
    (R.map (fun e => run.mean (fun tr =>
      Coins.indicator (decide (limit<twoHits forest S.slots miss tr e))))).sum ≤
      (R.length:Rat)*centeredPrice β maxJump
        (forest.map (contactCount G (vertices S.slots))).sum limit := by
  apply sum_cap_rat
  intro e he
  have hl := hit e.low (mem_vertices.mpr ⟨e,he,.inl rfl⟩)
  have hh := hit e.high (mem_vertices.mpr ⟨e,he,.inr rfl⟩)
  exact paired_centered_tail run _ _ _ (List.length_map ..) floor floorPos enough β β0 β1
    hl hh maxJump (fun b hb => by obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb; exact top x hx)
    limit slack

/-- Big-anchor calibration: product bounds need only cover the protected
tests. A common centered bound controls the count of hard ordinary rows. -/
theorem select_mixed_prices {H : Graph w} (R : List (Edge w)) (same : R.length=r)
    (rn : R.Nodup) (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (anchor : Fin G.order) (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (q : Rat) (one : 1≤q) (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (j d B U M : Nat) (dl : (2*K)*j≤d)
    (margin : 2*d+B < R.length) (reserve : B+U≤(anchorSlots G S.slots anchor).length)

    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤M)
    (slack : 0<((d/2+1 : Nat):Rat)-β*(((forest.map (contactCount G (vertices S.slots))).sum):Rat))
    (price : priceRoster (anchorSlots G S.slots anchor) forest miss R floor q U+
      ((R.length:Rat)*centeredPrice β M (forest.map (contactCount G (vertices S.slots))).sum d)/
        ((B+1 : Nat):Rat)<1) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  refine S.select_forest_exposure R same rn matching available forest fn anchor miss run
    j d B U dl margin reserve ?_
  have a := expected_row_failures (anchorSlots G S.slots anchor) forest miss R run floor
    floorPos enough q one U
  have b := S.centered_row_bound forest miss R run floor floorPos enough β β0 β1 M d hit top slack
  have pos : 0<((B+1 : Nat):Rat) := Rat.natCast_pos.mpr (by omega)
  simp only [Rat.div_def] at price ⊢
  have h := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  grind


theorem from_mixed_prices {H : Graph w} (R : List (Edge w)) (same : R.length=r)
    (rn : R.Nodup) (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup)
    (anchor : Fin G.order) (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (q : Rat) (one : 1≤q) (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (j d B U M : Nat) (dl : (2*K)*j≤d)
    (margin : 2*d+B < R.length) (reserve : B+U≤(anchorSlots G S.slots anchor).length)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤M)
    (slack : 0<((d/2+1 : Nat):Rat)-β*(((forest.map (contactCount G (vertices S.slots))).sum):Rat))
    (price : priceRoster (anchorSlots G S.slots anchor) forest miss R floor q U+
      ((R.length:Rat)*centeredPrice β M (forest.map (contactCount G (vertices S.slots))).sum d)/
        ((B+1 : Nat):Rat)<1) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_mixed_prices R same rn matching available forest fn anchor miss run
    floor floorPos enough q one β β0 β1 j d B U M dl margin reserve hit top slack price) real

end OrdinarySlots
end BHPT.SmallCore
