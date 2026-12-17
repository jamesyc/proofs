module
public import BHPT.NibbleExposureRate
public import BHPT.CoinConditional

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def mixedWidth (B D : Nat) (C : Rat) : Rat := 2*C^B*((B+B*B:Nat):Rat)*(D:Rat)

theorem mixed_test_width (S : State G) (T : ProductTest v m) (B D : Nat) (b0 : 1≤B)
    (rank : ∀ e,(G.support e).length≤B)
    (terms : ∀ t∈T,t.length≤B)
    (incidence : ∀ x, count T (fun t => hasSite t x)≤D)
    (C : Rat) (c1 : 1≤C) (box : ∀ t∈T, ∀ f∈t,f.Boxed C) (a : Address v m) :
    HasWidth (testScore S T) a (mixedWidth B D C) := by
  intro ω
  let ω₀ := put ω a false
  let ω₁ := put ω a true
  obtain ⟨Y,yl,stable⟩ := potential_away_edit S a ω B b0 rank
  have n := affected_tests_count T Y D (fun x _ => incidence x)
  let K := 2*C^B
  have k0 : 0≤K := Rat.mul_nonneg (by decide) (Rat.pow_nonneg (by grind))
  have step t (ht : t∈T) :
      Box (termScore S t ω₁-termScore S t ω₀) (if meetsSites t Y then K else 0) := by
    by_cases e : meetsSites t Y=true
    · rw [ite_eq_left e]
      have f₀ := (term_score_box S t (box t ht) ω₀).weaken (power_exp_growth c1 (terms t ht))
      have f₁ := (term_score_box S t (box t ht) ω₁).weaken (power_exp_growth c1 (terms t ht))
      have e : C^B+C^B=K := by dsimp [K]; grind
      rw [←e]
      exact f₁.sub f₀
    · rw [ite_eq_right e]
      have eq : termScore S t ω₁=termScore S t ω₀ := by
        unfold termScore
        apply congrArg List.prod
        apply List.map_congr_left
        intro f hf
        have away : f.site∉Y := fun h => e (List.any_eq_true.mpr ⟨f.site,h,
          List.any_eq_true.mpr ⟨f,hf,decide_eq_true rfl⟩⟩)
        exact (stable f.site away f.value f.base f.ref).symm
      rw [eq,Rat.sub_self]
      exact ⟨by grind,Rat.le_refl⟩
  have boxSum := sum_box T (fun t => termScore S t ω₁-termScore S t ω₀)
    (fun t => if meetsSites t Y then K else 0) step
  rw [rat_sum_map_sub,←sum_filter_as_ite,rat_sum_const] at boxSum
  have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (Nat.le_trans n (Nat.mul_le_mul_right D yl))) k0
  have eq : (((B+B*B)*D:Nat):Rat)*K=mixedWidth B D C := by
    rw [Rat.natCast_mul]
    dsimp [K,mixedWidth]
    grind
  rw [eq] at r
  have final := boxSum.weaken r
  change Box (testScore S T ω₁-testScore S T ω₀) _ at final
  exact ⟨by have h := final.2; grind,by have h := final.1; grind⟩

theorem mixed_test_exposure_stable (S : State G) (T : ProductTest v m) (U : List (Fin v))
    (contains : ∀ t∈T,∀ f∈t,f.site∈U) {ω σ : Address v m→Bool}
    (early : ∀ f, touchesTest G U f=true → ω (.inl f)=σ (.inl f))
    (late : ∀ f, lateRelevant S U (fun f => ω (.inl f)) f=true → ω (.inl f)=σ (.inl f))
    (drop : ∀ x∈U, ω (.inr x)=σ (.inr x)) :
    testScore S T ω=testScore S T σ := by
  unfold testScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  unfold termScore
  apply congrArg List.prod
  apply List.map_congr_left
  intro f hf
  have hx := contains t ht f hf
  exact observed_potential_stable S U early late hx (drop f.site hx) f.value f.base f.ref

theorem overlay_put_late (A : List α) [DecidableEq α] {a : α} (ha : a∉A) (ω σ : α→Bool) (b : Bool) :
    overlay A ω (put σ a b)=put (overlay A ω σ) a b := by
  funext x
  by_cases he : x=a
  · subst x
    simp [overlay,ha]
  · by_cases h : x∈A <;> simp [overlay,put,he,h]

theorem second_disjoint (a : Address v m) (U : List (Fin v)) (ha : a∈secondLayer G U) :
    a∉firstLayer G U := by
  intro h
  have u := (List.mem_filter.mp h).2
  have w := (List.mem_filter.mp ha).2
  change seen G U a=true at u
  change (!seen G U a)=true at w
  simp [u] at w

theorem late_width (S : State G) (U : List (Fin v)) (T : ProductTest v m) (W : Rat)
    (contains : ∀ t∈T,∀ f∈t,f.site∈U)
    (original : ∀ a,HasWidth (testScore S T) a W) (ω : Address v m→Bool)
    {a : Address v m} (ha : a∈secondLayer G U) :
    HasWidth (fun σ => testScore S T (overlay (firstLayer G U) ω σ)) a
      (if stillRelevant S U ω a then W else 0) := by
  let A := firstLayer G U
  have na : a∉A := second_disjoint a U ha
  intro σ
  by_cases r : stillRelevant S U ω a=true
  · change testScore S T (overlay A ω (put σ a true))≤testScore S T (overlay A ω (put σ a false))+_ ∧
      testScore S T (overlay A ω (put σ a false))≤testScore S T (overlay A ω (put σ a true))+_
    rw [ite_eq_left r]
    simp only [overlay_put_late A na]
    exact original a (overlay A ω σ)
  · let σ₀ := overlay A ω (put σ a false)
    let σ₁ := overlay A ω (put σ a true)
    have early ω' (e : Fin m) (h : touchesTest G U e=true) :
        overlay A ω ω' (.inl e)=ω (.inl e) := by
      have ha' : Sum.inl e∈A := List.mem_filter.mpr ⟨address_mem _,h⟩
      exact ite_eq_left ha'
    have core : provisional S U (fun e => σ₀ (.inl e))=
        provisional S U (fun e => ω (.inl e)) :=
      provisional_eq S U _ _ (early _)
    have e : testScore S T σ₀=testScore S T σ₁ := by
      apply mixed_test_exposure_stable S T U contains
      · intro f hf
        exact (early _ f hf).trans (early _ f hf).symm
      · intro f hf
        have ne : Sum.inl f≠a := by
          intro he
          have h' : stillRelevant S U ω (.inl f)=true := by
            change lateRelevant S U (fun e => ω (.inl e)) f=true
            unfold lateRelevant at hf ⊢
            rwa [core] at hf
          rw [he] at h'
          exact r h'
        change overlay A ω (put σ a false) (.inl f)=overlay A ω (put σ a true) (.inl f)
        unfold overlay
        by_cases h : Sum.inl f∈A <;> simp [h,put_other false ne,put_other true ne]
      · intro x hx
        have f : Sum.inr x∈A := List.mem_filter.mpr ⟨address_mem _,decide_eq_true hx⟩
        simp [σ₀,σ₁,overlay,f]
    change testScore S T σ₁≤testScore S T σ₀+_ ∧ testScore S T σ₀≤testScore S T σ₁+_
    rw [ite_eq_right r,e,Rat.add_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩

end BHPT.Nibble
