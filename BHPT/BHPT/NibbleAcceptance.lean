module
public import BHPT.NibbleLocality
public import BHPT.NibbleSurvivalEstimate
public import BHPT.InfluenceCauchy

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def competing (S : State G) (e : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun f => decide (f≠e) && ((G.support f).all S.active && clash G e f)

def acceptedBits (S : State G) (e : Fin m) : List (Address v m×Bool) :=
  (Sum.inl e,true)::((competing S e).map fun f => (Sum.inl f,false))

theorem competing_mem {S : State G} {e f : Fin m} :
    f∈competing S e ↔ f≠e ∧ (G.support f).all S.active=true ∧ clash G e f=true := by
  simp [competing]

theorem acceptedBits_nd (S : State G) (e : Fin m) : ((acceptedBits S e).map Prod.fst).Nodup := by
  simp only [acceptedBits,List.map_cons,List.map_map,Function.comp_def]
  apply List.nodup_cons.mpr
  refine ⟨?_,List.Pairwise.map Sum.inl (fun _ _ h eq => h (Sum.inl.inj eq))
    ((List.nodup_finRange m).filter _)⟩
  intro h
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
  exact (competing_mem.mp hf).1 (Sum.inl.inj eq)

theorem accepted_pattern (S : State G) (e : Fin m) (active : (G.support e).all S.active=true)
    (ω : Address v m→Bool) :
    isolated S (fun f => ω (.inl f)) e = takes (acceptedBits S e) ω := by
  apply Bool.eq_iff_iff.mpr
  have selected : isolated S (fun f => ω (.inl f)) e=true ↔ e∈selected S (fun f => ω (.inl f)) :=
    ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange _,h⟩,fun h => (List.mem_filter.mp h).2⟩
  have bits : takes (acceptedBits S e) ω=true ↔
      ω (.inl e)=true ∧ ∀ f∈competing S e, ω (.inl f)=false := by
    simp only [takes,acceptedBits,List.all_cons,List.all_map,Function.comp_def,
      Bool.and_eq_true_iff,List.all_eq_true]
    constructor
    · rintro ⟨he,hf⟩
      refine ⟨?_,fun f hm => ?_⟩
      · cases q : ω (.inl e) <;> simp [validBit,q] at *
      · have kw := hf f hm
        cases q : ω (.inl f) <;> simp [validBit,q] at *
    · rintro ⟨he,hf⟩
      exact ⟨by simp [validBit,he],fun f hm => by simp [validBit,hf f hm]⟩
  rw [selected,selected_iff_forbidden,bits]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨(Bool.and_eq_true_iff.mp p).1,?_⟩
    intro f hf
    obtain ⟨hne,ha,hc⟩ := competing_mem.mp hf
    cases hw : ω (.inl f)
    · rfl
    · have q := h f hne (Bool.and_eq_true_iff.mpr ⟨hw,ha⟩)
      rw [hc] at q
      cases q
  · rintro ⟨he,h⟩
    refine ⟨Bool.and_eq_true_iff.mpr ⟨he,active⟩,?_⟩
    intro f hne hf
    cases hc : clash G e f
    · rfl
    · have q := h f (competing_mem.mpr ⟨hne,(Bool.and_eq_true_iff.mp hf).2,hc⟩)
      have r := (Bool.and_eq_true_iff.mp hf).1
      change ω (.inl f)=true at r
      rw [q] at r
      cases r

theorem acceptance_exact (S : State G) (p : Address v m→Rat) (e : Fin m)
    (active : (G.support e).all S.active=true) :
    expectation p (addresses v m) (fun ω => indicator (isolated S (fun f => ω (.inl f)) e)) =
      p (.inl e)*((competing S e).map fun f => 1-p (.inl f)).prod := by
  have e' : (fun ω => indicator (isolated S (fun f => ω (.inl f)) e)) =
      (fun ω => indicator (takes (acceptedBits S e) ω)) :=
    funext (fun ω => congrArg indicator (accepted_pattern S e active ω))
  rw [e',joint_event p _ _ (addresses_nodup v m) (acceptedBits_nd S e) (fun {a} _ => address_mem a)]
  simp [acceptedBits,List.map_map,Function.comp_def,prescribedWeight]

theorem acceptance_window (S : State G) (p : Address v m→Rat) (e : Fin m)
    (active : (G.support e).all S.active=true) (pOK : ∀ f, 0≤p (.inl f) ∧ p (.inl f)≤1) :
    let mean := expectation p (addresses v m) (fun ω => indicator (isolated S (fun f => ω (.inl f)) e));
    p (.inl e)*(1-((competing S e).map fun f => p (.inl f)).sum)≤mean ∧ mean≤p (.inl e) := by
  dsimp
  rw [acceptance_exact S p e active]
  have h := avoid_bounds (competing S e) (fun f => p (.inl f)) (fun f _ => pOK f)
  exact ⟨Rat.mul_le_mul_of_nonneg_left h.2.1 (pOK e).1,
    by simpa only [Rat.mul_one] using (Rat.mul_le_mul_of_nonneg_left h.2.2 (pOK e).1)⟩

theorem competing_charge (S : State G) (e : Fin m) (mark : Fin m→Rat) (budget : Rat)
    (nonnegative : ∀ f, 0≤mark f)
    (rows : ∀ x∈G.support e, ((markedPositions S [x]).map mark).sum≤budget) :
    ((competing S e).map mark).sum≤((G.support e).length:Rat)*budget := by
  let F := List.finRange m
  let pay (f : Fin m) (x : Fin v) : Rat := if addressIncidence S x f then mark f else 0
  have localBound f (hf : f∈F) :
      (if f∈competing S e then mark f else 0)≤((G.support e).map (pay f)).sum := by
    by_cases h : f∈competing S e
    · have hf' := competing_mem.mp h
      obtain ⟨x,hx,hf⟩ := (clash_iff G).mp hf'.2.2
      have inf : addressIncidence S x f=true :=
        Bool.and_eq_true_iff.mpr ⟨hf'.2.1,decide_eq_true hf⟩
      have main := one_mem_le_sum (G.support e) (pay f) (fun z _ => by
        unfold pay
        split
        · exact nonnegative f
        · exact Rat.le_refl) hx
      simpa [pay,h,inf] using main
    · rw [ite_eq_right h]
      apply sum_nonneg
      intro x _
      dsimp [pay]
      split
      · exact nonnegative f
      · exact Rat.le_refl
  have flattened := rat_sum_map_le F _ _ localBound
  rw [rat_sum_map_swap] at flattened
  have tail := rat_sum_map_le (G.support e) (fun x => (F.map fun f => pay f x).sum)
    (fun _ => budget) (fun x hx => by
      have eq : (F.map fun f => pay f x).sum = ((markedPositions S [x]).map mark).sum := by
        unfold markedPositions
        rw [sum_filter_as_ite]
        apply congrArg List.sum
        apply List.map_congr_left
        intro f _
        change (if addressIncidence S x f then mark f else 0)=(if touching S [x] f then mark f else 0)
        have same : touching S [x] f=true ↔ addressIncidence S x f=true := by
          simp [addressIncidence,touching]
        by_cases h : addressIncidence S x f=true
        · rw [ite_eq_left h,ite_eq_left (same.mpr h)]
        · rw [ite_eq_right h,ite_eq_right (fun e => h (same.mp e))]
      exact eq.symm ▸ rows x hx)
  rw [rat_sum_const] at tail
  have before : (F.map fun f => if f∈competing S e then mark f else 0).sum =
      ((competing S e).map mark).sum := by
    unfold competing
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro f _
    simp
  rw [before] at flattened
  exact Rat.le_trans flattened tail

end BHPT.Nibble
