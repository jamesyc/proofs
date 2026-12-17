module
public import BHPT.NibbleTestScore
public import BHPT.NibbleLocality

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def touchesTest (G : Hypergraph v m) (U : List (Fin v)) (e : Fin m) : Bool :=
  (G.support e).any fun x => decide (x∈U)

def provisional (S : State G) (U : List (Fin v)) (H : Fin m→Bool) : List (Fin m) :=
  selected S (fun e => touchesTest G U e && H e)

def lateRelevant (S : State G) (U : List (Fin v)) (H : Fin m→Bool) (f : Fin m) : Bool :=
  (provisional S U H).any fun e => clash G e f

theorem provisional_is_seen (S : State G) (U : List (Fin v)) (H : Fin m→Bool) {e : Fin m}
    (he : e∈provisional S U H) : touchesTest G U e=true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (selected_proposed he)).1).1

theorem provisional_count (S : State G) (U : List (Fin v)) (H : Fin m→Bool) :
    (provisional S U H).length≤U.length := by
  classical
  let P := provisional S U H
  have wit e (he : e∈P) : ∃ x∈G.support e,x∈U := by
    simpa only [touchesTest,List.any_eq_true,decide_eq_true_eq] using provisional_is_seen S U H he
  let g (e : Fin m) : Fin v := if eh : e∈P then Classical.choose (wit e eh)
    else Classical.choose (List.exists_mem_of_ne_nil _ (G.present e))
  have spec e (he : e∈P) : g e∈G.support e ∧ g e∈U := by
    dsimp only [g]
    rw [dite_eq_left he]
    exact Classical.choose_spec (wit e he)
  change P.length≤U.length
  apply injective_image_le P U g ((List.nodup_finRange m).filter _)
  · intro a b ha hb eq
    apply Classical.byContradiction
    intro neq
    exact selected_away ha hb neq _ (spec a ha).1 (eq.symm ▸ (spec b hb).1)
  · intro e he
    exact (spec e he).2

theorem masked_proposed (S : State G) (U : List (Fin v)) (H : Fin m→Bool) (f : Fin m) :
    proposed S (fun f => touchesTest G U f && H f) f =
      (touchesTest G U f && proposed S H f) := by simp [proposed,Bool.and_assoc]

theorem early_selected (S : State G) (U : List (Fin v)) (H : Fin m→Bool) {e : Fin m}
    (he : touchesTest G U e=true) (sel : e∈selected S H) : e∈provisional S U H := by
  have sel' := selected_iff_forbidden.mp sel
  apply selected_iff_forbidden.mpr
  rw [masked_proposed]
  refine ⟨Bool.and_eq_true_iff.mpr ⟨he,sel'.1⟩,?_⟩
  intro f ne prop
  rw [masked_proposed] at prop
  exact sel'.2 f ne (Bool.and_eq_true_iff.mp prop).2

theorem provisional_eq (S : State G) (U : List (Fin v)) (H K : Fin m→Bool)
    (early : ∀ f,touchesTest G U f=true → H f=K f) :
    provisional S U H=provisional S U K := by
  have e : (fun f => touchesTest G U f && H f)=(fun f => touchesTest G U f && K f) := by
    funext f
    cases h : touchesTest G U f
    · rfl
    · simp [early f h]
  unfold provisional
  rw [e]

theorem isolated_read_stable (S : State G) (U : List (Fin v)) (H K : Fin m→Bool)
    (early : ∀ f,touchesTest G U f=true → H f=K f)
    (late : ∀ f,lateRelevant S U H f=true → H f=K f)
    {e : Fin m} (he : touchesTest G U e=true) :
    e∈selected S H ↔ e∈selected S K := by
  have q : provisional S U H=provisional S U K := provisional_eq S U H K early
  have way (J L : Fin m→Bool) (same : J e=L e)
      (P : provisional S U J=provisional S U H)
      (compatible : ∀ f,lateRelevant S U H f=true → J f=L f) (hj : e∈selected S J) :
      e∈selected S L := by
    have j := selected_iff_forbidden.mp hj
    have prov : e∈provisional S U H := P ▸ early_selected S U J he hj
    apply selected_iff_forbidden.mpr
    refine ⟨by simpa only [proposed,←same] using j.1,?_⟩
    intro f ne prop
    cases hc : clash G e f
    · rfl
    · have relevant : lateRelevant S U H f=true :=
        List.any_eq_true.mpr ⟨e,prov,hc⟩
      have prev : proposed S J f=true := by simpa only [proposed,compatible f relevant] using prop
      exact False.elim (by have contrad := (selected_iff_forbidden.mp hj).2 f ne prev; simp [hc] at contrad)
  exact ⟨way H K (early e he) rfl late,way K H (early e he).symm q.symm (fun f h => (late f h).symm)⟩

/-- After the first reveal, an outside edge can affect a local test
only if it touches a still-isolated provisional edge. -/
theorem observed_potential_stable (S : State G) (U : List (Fin v)) {ω σ : Address v m→Bool}
    (early : ∀ f,touchesTest G U f=true → ω (.inl f)=σ (.inl f))
    (late : ∀ f,lateRelevant S U (fun g => ω (.inl g)) f=true → ω (.inl f)=σ (.inl f))
    {x : Fin v} (hx : x∈U) (drop : ω (.inr x)=σ (.inr x))
    (f : Fin m→Rat) (base ref : Rat) :
    potential S x f base ref ω=potential S x f base ref σ := by
  have obs e (he : x∈G.support e) : touchesTest G U e=true :=
    List.any_eq_true.mpr ⟨x,he,decide_eq_true hx⟩
  have swept_eq : swept S (fun e => ω (.inl e)) x=swept S (fun e => σ (.inl e)) x := by
    unfold swept
    apply List.any_congr rfl
    intro e
    by_cases he : x∈G.support e
    · simp [proposed,early e (obs e he)]
    · simp [he]
  have remain_eq : liveAfter S x ω=liveAfter S x σ := by
    simp [liveAfter,remaining,swept_eq,drop]
  have js : jumpSum S x f base ω=jumpSum S x f base σ := by
    unfold jumpSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    by_cases he : x∈G.support e
    · have w := isolated_read_stable S U (fun f => ω (.inl f)) (fun f => σ (.inl f)) early late (obs e he)
      have eq : isolated S (fun f => ω (.inl f)) e=isolated S (fun f => σ (.inl f)) e := by
        apply Bool.eq_iff_iff.mpr
        simpa only [selected,List.mem_filter,List.mem_finRange,true_and] using w
      simp [he,eq]
    · simp [he]
  simp [potential,remain_eq,js]

end BHPT.Nibble
