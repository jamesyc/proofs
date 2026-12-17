module
public import BHPT.CoinDisjointReads
public import BHPT.PinMergeMoments
public import BHPT.PinMergeRead

@[expose] public section

namespace BHPT.Coins
variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Injective tagging preserves the full Bernoulli experiment, not just
individual expectations. -/
theorem expectation_tag (p : β→Rat) (L : List α) (tag : α→β)
    (inj : ∀ {a b},tag a=tag b→a=b) (F : (α→Bool)→Rat) :
    expectation p (L.map tag) (fun ω => F (ω ∘ tag))=(expectation (p ∘ tag) L F) := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih =>
    have E (b : Bool) :
        (fun ω => F ((put ω (tag a) b) ∘ tag))=(fun ω => (fun w => F (put w a b)) (ω ∘ tag)) := by
      funext ω
      apply congrArg F
      funext x
      by_cases h : x=a
      · subst x
        simp only [Function.comp_apply,put_same]
      · have t : tag x≠tag a := fun e => h (inj e)
        simp only [Function.comp_apply,put_other b h,put_other b t]
    simp only [List.map_cons,expectation,Function.comp_apply,E]
    have f := ih (fun w => F (put w a false))
    have t := ih (fun w => F (put w a true))
    rw [f,t]

end BHPT.Coins

namespace BHPT.AtomPrep.PinMerge

open Coins
variable {l r m : Nat}

abbrev MergeAddress (m : Nat) := Sum (Fin m) (Fin m)

def mergeAddresses (m : Nat) : List (MergeAddress m) :=
  (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

def taggedProb (s : Rat) : MergeAddress m→Rat :=
  Sum.elim (fun _ => s) (fun _ => 1/2)

noncomputable def taggedSelect (M : PairedLayers l r m) (x : Fin m) (d : Nat) (ω : MergeAddress m→Bool) : Rat :=
  indicator (selected M (ω ∘ Sum.inl) (ω ∘ Sum.inr) x d)

theorem merge_addresses_nodup (m : Nat) : (mergeAddresses m).Nodup := by
  unfold mergeAddresses
  apply List.nodup_append.mpr
  exact ⟨List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e => h (Sum.inl.inj e))),
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e => h (Sum.inr.inj e))),by
      intro a ha b hb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
      exact Sum.inl_ne_inr⟩

theorem tagged_merge_probability (M : PairedLayers l r m) (s : Rat) (x : Fin m) (d : Nat) :
    expectation (taggedProb s) (mergeAddresses m) (taggedSelect M x d)=mergeProbability M s x d := by
  let X : List (MergeAddress m) := (List.finRange m).map Sum.inl
  let Y : List (MergeAddress m) := (List.finRange m).map Sum.inr
  have ll a : Sum.inl a∈X := List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩
  have rr a : Sum.inr a∉X := fun h => by
    obtain ⟨u,_,h'⟩ := List.mem_map.mp h
    exact Sum.inl_ne_inr h'
  have piece (ω σ : MergeAddress m→Bool) :
      taggedSelect M x d (overlay X ω σ)=indicator (selected M (ω ∘ Sum.inl) (σ ∘ Sum.inr) x d) := by
    have p : ((overlay X ω σ) ∘ Sum.inl)=(ω ∘ Sum.inl) := by
      funext a
      simp only [Function.comp_apply,overlay,ite_eq_left (ll a)]
    have q : ((overlay X ω σ) ∘ Sum.inr)=(σ ∘ Sum.inr) := by
      funext a
      simp only [Function.comp_apply,overlay,ite_eq_right (rr a)]
    unfold taggedSelect
    rw [p,q]
  unfold mergeAddresses mergeProbability
  rw [expectation_overlay]
  change expectation (taggedProb s) X (fun ω => expectation (taggedProb s) Y
    (fun σ => taggedSelect M x d (overlay X ω σ)))=_
  have cond (ω : MergeAddress m→Bool) :
      expectation (taggedProb s) Y (fun σ => taggedSelect M x d (overlay X ω σ))=
      expectation (fun _ => (1:Rat)/2) (List.finRange m)
        (fun fair => indicator (selected M (ω ∘ Sum.inl) fair x d)) := by
    simp only [piece]
    exact expectation_tag (taggedProb s) (List.finRange m) Sum.inr
      (fun {_ _} h => Sum.inr.inj h) (fun fair => indicator (selected M (ω ∘ Sum.inl) fair x d))
  simp only [cond]
  exact expectation_tag (taggedProb s) (List.finRange m) Sum.inl
    (fun {_ _} h => Sum.inl.inj h) (fun keep =>
      expectation (fun _ => (1:Rat)/2) (List.finRange m) (fun fair => indicator (selected M keep fair x d)))

noncomputable def mergeReads (M : PairedLayers l r m) (x : Fin m) (d : Nat) :
    List (MergeAddress m) := by
  classical
  exact ((List.finRange m).filter (fun y => decide (Within M.clash (d+1) x y))).map Sum.inl ++
    ((List.finRange m).filter (fun y => decide (Within M.clash d x y))).map Sum.inr

theorem merge_reads_left {M : PairedLayers l r m} {x y : Fin m} {d : Nat} :
    (Sum.inl y : MergeAddress m)∈mergeReads M x d ↔ Within M.clash (d+1) x y := by
  classical
  simp only [mergeReads,List.mem_append,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,Sum.inl.injEq,reduceCtorEq,and_false,exists_false,or_false]
  exact ⟨fun ⟨a,h,e⟩ => e ▸ h,fun h => ⟨y,h,rfl⟩⟩

theorem merge_reads_right {M : PairedLayers l r m} {x y : Fin m} {d : Nat} :
    (Sum.inr y : MergeAddress m)∈mergeReads M x d ↔ Within M.clash d x y := by
  classical
  simp only [mergeReads,List.mem_append,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,Sum.inr.injEq,reduceCtorEq,and_false,exists_false,false_or]
  exact ⟨fun ⟨a,h,e⟩ => e ▸ h,fun h => ⟨y,h,rfl⟩⟩

theorem merge_reads_correct (M : PairedLayers l r m) (x : Fin m) (d : Nat) :
    Reads (mergeReads M x d) (taggedSelect M x d) := by
  intro ω σ eq
  exact congrArg indicator (exact_round_reads M d x
    (fun y hy => eq (.inl y) (merge_reads_left.mpr hy))
    (fun y hy => eq (.inr y) (merge_reads_right.mpr hy)))

/-- Conditioned on the current two matchings, separated read regions
factor exactly in the common tagged experiment. No future merge or
different protection state is inferred to be independent here. -/
theorem separated_merge_pair (M : PairedLayers l r m) (s : Rat) (x y : Fin m) (d : Nat)
    (sep : ∀ a,Within M.clash (d+1) x a→¬Within M.clash (d+1) y a) :
    expectation (taggedProb s) (mergeAddresses m)
      (fun ω => taggedSelect M x d ω*taggedSelect M y d ω)=
       mergeProbability M s x d*mergeProbability M s y d := by
  have sub : mergeReads M x d ⊆ mergeAddresses m := by
    intro a _
    cases a with
    | inl u => exact List.mem_append_left _ (List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩)
    | inr u => exact List.mem_append_right _ (List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩)
  have higher (a b : Fin m) (L : Within M.clash d a b) : Within M.clash (d+1) a b := by
    obtain ⟨A,h,p⟩ := L
    exact ⟨A,h,by omega⟩
  have disj : ∀ a∈mergeReads M y d,a∉mergeReads M x d := by
    intro a hy hx
    cases a with
    | inl u => exact sep u (merge_reads_left.mp hx) (merge_reads_left.mp hy)
    | inr u => exact sep u (higher _ _ (merge_reads_right.mp hx)) (higher _ _ (merge_reads_right.mp hy))
  rw [disjoint_reads_product _ _ _ _ (merge_addresses_nodup m) sub disj _ _
    (merge_reads_correct M x d) (merge_reads_correct M y d),tagged_merge_probability,tagged_merge_probability]

end BHPT.AtomPrep.PinMerge
