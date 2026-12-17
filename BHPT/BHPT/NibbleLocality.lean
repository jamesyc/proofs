module
public import BHPT.NibbleRound
public import BHPT.BinaryCounts

@[expose] public section

namespace BHPT.Nibble

open Binary
variable {v m : Nat} {G : Hypergraph v m}

structure AddOne (H K : Fin m→Bool) (e : Fin m) : Prop where
  old : H e=false
  new : K e=true
  same : ∀ f, f≠e → K f=H f

theorem mark_mono {H K : Fin m→Bool} {e : Fin m} (gain : AddOne H K e)
    (S : State G) {a : Fin m} (h : proposed S H a=true) :
    proposed S K a=true := by
  have q := Bool.and_eq_true_iff.mp h
  have k : K a=true := by
    by_cases eq : a=e
    · rw [eq,gain.new]
    · rw [gain.same a eq,q.1]
  exact Bool.and_eq_true_iff.mpr ⟨k,q.2⟩

theorem proposed_agrees {H K : Fin m→Bool} {e : Fin m} (gain : AddOne H K e)
    (S : State G) {a : Fin m} (ne : a≠e) :
    proposed S K a=proposed S H a := by
  simp only [proposed,gain.same a ne]

theorem selected_iff_forbidden {S : State G} {hold : Fin m→Bool} {a : Fin m} :
    a∈selected S hold ↔ proposed S hold a=true ∧
      ∀ b, b≠a → proposed S hold b=true → clash G a b=false := by
  simp only [selected,List.mem_filter,List.mem_finRange,true_and,isolated,Bool.and_eq_true_iff,
    Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
  constructor
  · rintro ⟨prop,h⟩
    refine ⟨prop,fun b ne hb => ?_⟩
    have t := h b True.intro
    cases q : clash G a b <;> simp_all
  · rintro ⟨prop,h⟩
    refine ⟨prop,fun b _ hb => ?_⟩
    have falseClash := h b hb.1 hb.2.1
    rw [falseClash] at hb
    cases hb.2.2

theorem gained_only_added {H K : Fin m→Bool} {e : Fin m} (gain : AddOne H K e)
    (S : State G) {a : Fin m} (h : a∈selected S K) (ne : a≠e) :
    a∈selected S H := by
  have hh := selected_iff_forbidden.mp h
  apply selected_iff_forbidden.mpr
  exact ⟨(proposed_agrees gain S ne) ▸ hh.1,fun b ne' hb => hh.2 b ne' (mark_mono gain S hb)⟩

theorem lost_meets_added {H K : Fin m→Bool} {e : Fin m} (gain : AddOne H K e)
    (S : State G) {a : Fin m} (h : a∈selected S H) (gone : a∉selected S K) :
    ∃ x∈G.support a, x∈G.support e := by
  classical
  have hh := selected_iff_forbidden.mp h
  have hN := mark_mono gain S hh.1
  have na : ¬∀ b, b≠a → proposed S K b=true → clash G a b=false :=
    fun a' => gone (selected_iff_forbidden.mpr ⟨hN,a'⟩)
  obtain ⟨b,hb⟩ := Classical.not_forall.mp na
  by_cases eq : b=e
  · subst b
    have clashTrue : clash G a e=true := by
      cases hcl : clash G a e
      · exact False.elim (hb (fun _ _ => hcl))
      · rfl
    exact (clash_iff G).mp clashTrue
  · exact False.elim (hb (fun ne h => hh.2 b ne ((proposed_agrees gain S eq) ▸ h)))

def removedSelection (S : State G) (H K : Fin m→Bool) : List (Fin m) :=
  Binary.complement (selected S H) (selected S K)

theorem lost_count {H K : Fin m→Bool} {e : Fin m} (gain : AddOne H K e)
    (S : State G) : (removedSelection S H K).length≤(G.support e).length := by
  classical
  let Z := removedSelection S H K
  have isLost a (h : a∈Z) : a∈selected S H ∧ a∉selected S K := by
    have hm := List.mem_filter.mp h
    refine ⟨hm.1,fun q => ?_⟩
    have h₂ : (!decide (a∈selected S K))=true := hm.2
    rw [decide_eq_true q] at h₂
    cases h₂
  have share {a : Fin m} (h : a∈Z) : ∃ x∈G.support a,x∈G.support e :=
    lost_meets_added gain S (isLost a h).1 (isLost a h).2
  let key (a : Fin m) : Fin v := if h : a∈Z then Classical.choose (share h)
    else Classical.choose (List.exists_mem_of_ne_nil _ (G.present e))
  have spec a (ha : a∈Z) : key a∈G.support a ∧ key a∈G.support e := by
    dsimp [key]
    rw [dite_eq_left ha]
    exact Classical.choose_spec (share ha)
  have nd : Z.Nodup := ((List.nodup_finRange m).filter _).filter _
  apply injective_image_le Z (G.support e) key nd
  · intro a b hA hB eab
    apply Classical.byContradiction
    intro ne
    exact selected_away (isLost a hA).1 (isLost b hB).1 ne _ (spec a hA).1 (eab.symm ▸ (spec b hB).1)
  · intro a ha
    exact (spec a ha).2

end BHPT.Nibble
