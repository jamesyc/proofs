module
public import BHPT.SmallCoreMaskCoinCalibrate

@[expose] public section

/-! Actual one-address and two-address statistics for the mask
construction, with proof of their exact Bernoulli means. -/
namespace BHPT.SmallCore.MaskCoins
open SafePairs

private theorem singleton_reads (L : List α) (f : α→β) :
    L.flatMap (fun e => [f e])=L.map f := by
  induction L with
  | nil => rfl
  | cons e L ih => simp [ih]

theorem double_reads_nodup (L : List α) (nd : L.Nodup) (f g : α→β)
    (fi : ∀ {x y},f x=f y→x=y) (gi : ∀ {x y},g x=g y→x=y)
    (disj : ∀ x y,f x≠g y) :
    (L.flatMap (fun x => [f x,g x])).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a L ih =>
    have both := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨?_,ih both.2,?_⟩
    · simp [disj a a]
    · intro x xm y ym eq
      obtain ⟨v,vm,side⟩ := List.mem_flatMap.mp ym
      simp only [List.mem_cons,List.not_mem_nil,or_false] at xm side
      rcases xm with hx | hx <;> rcases side with hy | hy <;> rw [hx,hy] at eq
      · exact both.1 ((fi eq).symm ▸ vm)
      · exact disj a v eq
      · exact disj v a eq.symm
      · exact both.1 ((gi eq).symm ▸ vm)

theorem double_reads_length (L : List α) (f g : α→β) :
    (L.flatMap (fun x => [f x,g x])).length=2*L.length := by
  simp only [List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add]
  rw [DegreeLedger.sum_map_const]

def linear (f : Fin k→Addr b q) (inj : ∀ {x y},f x=f y→x=y)
    (w : Fin k→Rat) (nonneg : ∀ e,0≤w e) (cap : ∀ e,w e≤2) (fits : k≤44*q) : Check b q where
  terms := (List.finRange k).map fun i => ⟨[(f i,true)],w i,nonneg i⟩
  disjointRead := by
    simp only [List.flatMap_map,List.map_cons,List.map_nil,singleton_reads]
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne eq => ne (inj eq)))
  readBudget := by
    simp only [List.flatMap_map,List.map_cons,List.map_nil,singleton_reads,List.length_map,
      List.length_finRange]
    exact fits
  weightCap := by
    intro t mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact cap i

def paired (f g : Fin k→Addr b q) (fi : ∀ {x y},f x=f y→x=y) (gi : ∀ {x y},g x=g y→x=y)
    (apart : ∀ x y,f x≠g y) (w : Fin k→Rat) (nonneg : ∀ e,0≤w e) (cap : ∀ e,w e≤2)
    (fits : 2*k≤44*q) : Check b q where
  terms := (List.finRange k).map fun i => ⟨[(f i,true),(g i,true)],w i,nonneg i⟩
  disjointRead := by
    simp only [List.flatMap_map,List.map_cons,List.map_nil]
    exact double_reads_nodup _ (List.nodup_finRange _) f g fi gi apart
  readBudget := by
    simp only [List.flatMap_map,List.map_cons,List.map_nil,double_reads_length,List.length_finRange]
    exact fits
  weightCap := by
    intro t mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact cap i

theorem linear_observed {f : Fin k→Addr b q} {inj : ∀ {x y},f x=f y→x=y}
    {w : Fin k→Rat} {nonneg : ∀ e,0≤w e} {cap : ∀ e,w e≤2} {fits : k≤44*q}
    (ω : Addr b q→Bool) :
    (linear f inj w nonneg cap fits).observed false ω =
      rowMass (List.finRange k) (fun i => w i*Coins.indicator (ω (f i))) := by
  simp only [Check.observed,Bool.false_eq_true,ite_false,Coins.score,linear,List.map_map,Function.comp_def]
  apply rowMass_congr
  intro i _
  simp [Coins.TestTerm.score,Coins.takes,Coins.validBit]

theorem paired_observed {f g : Fin k→Addr b q}
    {fi : ∀ {x y},f x=f y→x=y} {gi : ∀ {x y},g x=g y→x=y} {apart : ∀ x y,f x≠g y}
    {w : Fin k→Rat} {nonneg : ∀ e,0≤w e} {cap : ∀ e,w e≤2} {fits : 2*k≤44*q}
    (ω : Addr b q→Bool) :
    (paired f g fi gi apart w nonneg cap fits).observed false ω =
      rowMass (List.finRange k) (fun i => w i*Coins.indicator (ω (f i) && ω (g i))) := by
  simp only [Check.observed,Bool.false_eq_true,ite_false,Coins.score,paired,List.map_map,Function.comp_def]
  apply rowMass_congr
  intro i _
  simp [Coins.TestTerm.score,Coins.takes,Coins.validBit]

theorem linear_expected {f : Fin k→Addr b q} {inj : ∀ {x y},f x=f y→x=y}
    {w : Fin k→Rat} {nonneg : ∀ e,0≤w e} {cap : ∀ e,w e≤2} {fits : k≤44*q} (σ : Rat) :
    Coins.expectation (fun _ => σ) (tape b q) ((linear f inj w nonneg cap fits).observed false)=
      σ*rowMass (List.finRange k) w := by
  let terms := (List.finRange k).map (fun i =>
    (⟨[(f i,true)],w i,nonneg i⟩ : Coins.TestTerm (Addr b q)))
  have form : (linear f inj w nonneg cap fits).observed false=
      (fun ω => (terms.map fun t => t.score ω).sum) := rfl
  rw [form,Coins.expectation_sum]
  simp only [terms,List.map_map,Function.comp_def]
  have point (i : Fin k) :
      Coins.expectation (fun _ => σ) (tape b q) (⟨[(f i,true)],w i,nonneg i⟩ : Coins.TestTerm _).score =
        σ*w i := by
    rw [Check.term_mean σ _ (by simp) (by intro t h; simp at h; rw [h])]
    simp [Rat.pow_succ,Rat.mul_comm]
  change rowMass (List.finRange k) _=_
  rw [rowMass_congr _ _ _ (fun i _ => point i),rowMass_scale]

theorem paired_expected {f g : Fin k→Addr b q}
    {fi : ∀ {x y},f x=f y→x=y} {gi : ∀ {x y},g x=g y→x=y} {apart : ∀ x y,f x≠g y}
    {w : Fin k→Rat} {nonneg : ∀ e,0≤w e} {cap : ∀ e,w e≤2} {fits : 2*k≤44*q} (σ : Rat) :
    Coins.expectation (fun _ => σ) (tape b q) ((paired f g fi gi apart w nonneg cap fits).observed false)=
      σ*σ*rowMass (List.finRange k) w := by
  let terms := (List.finRange k).map (fun i =>
    (⟨[(f i,true),(g i,true)],w i,nonneg i⟩ : Coins.TestTerm (Addr b q)))
  have form : (paired f g fi gi apart w nonneg cap fits).observed false=
      (fun ω => (terms.map fun t => t.score ω).sum) := rfl
  rw [form,Coins.expectation_sum]
  simp only [terms,List.map_map,Function.comp_def]
  have point (i : Fin k) :
      Coins.expectation (fun _ => σ) (tape b q) (⟨[(f i,true),(g i,true)],w i,nonneg i⟩ : Coins.TestTerm _).score =
        σ*σ*w i := by
    rw [Check.term_mean σ _ (by simp [apart i i]) (by
      intro t h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> rfl)]
    simp only [List.length_cons,List.length_nil,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind
  change rowMass (List.finRange k) _=_
  rw [rowMass_congr _ _ _ (fun i _ => point i),rowMass_scale]

theorem negative_observed (C : Check b q) (ω : Addr b q→Bool) : C.observed true ω= -(C.observed false ω) := rfl

theorem negative_expected (C : Check b q) (σ : Rat) :
    Coins.expectation (fun _ => σ) (tape b q) (C.observed true)=
      -(Coins.expectation (fun _ => σ) (tape b q) (C.observed false)) := by
  have t := Coins.exp_scale (fun _ => σ) (tape b q) (C.observed false) (-1)
  have e : (fun u => (-1:Rat)*C.observed false u) = C.observed true := by
    funext u
    rw [negative_observed]
    grind
  rw [e] at t
  grind

end BHPT.SmallCore.MaskCoins
