module
public import BHPT.SmallCoreGiantPrimaryRejoin

@[expose] public section

namespace BHPT.SmallCore

/-- All requests at one primary have one common head stock. Each
giant may forbid its own off-pivot forest images, but no two
distinct original giants in the bin share a forbidden head.
Thus mixed-guest cuts see the whole head stock, while one-guest
cuts cost only that guest's exact isolated list. -/
theorem disjoint_bans_hall [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (L : List α) (R : List β) (owner : α→γ) (ban : γ→List β)
    (ln : L.Nodup) (rn : R.Nodup) (total : L.length≤R.length)
    (solo : ∀ a∈L,(bucket L owner (owner a)).length≤(Hall.without R (ban (owner a))).length)
    (disj : ∀ a∈L,∀ b∈L,owner a≠owner b→∀ z∈ban (owner a),z∉ban (owner b)) :
    Nonempty (Hall.Selection (fun a z => z∉ban (owner a)) L R) := by
  let mask (g : γ) := if g∈L.map owner then ban g else []
  have loss (a : α) (am : a∈L) : mask (owner a)=ban (owner a) := by
    unfold mask
    rw [ite_eq_left (List.mem_map.mpr ⟨a,am,rfl⟩)]
  have one (g : γ) : (bucket L owner g).length≤(Hall.without R (mask g)).length := by
    by_cases h : g∈L.map owner
    · obtain ⟨a,am,rfl⟩ := List.mem_map.mp h
      rw [loss a am]
      exact solo a am
    · have empty : bucket L owner g=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a am
        obtain ⟨al,ae⟩ := (mem_bucket _ _ _ _).mp am
        exact h (List.mem_map.mpr ⟨a,al,ae⟩)
      rw [empty]
      exact Nat.zero_le _
  have sep {g h : γ} {z : β} (zg : z∈mask g) (zh : z∈mask h) : g=h := by
    by_cases ag : g∈L.map owner
    · by_cases ah : h∈L.map owner
      · obtain ⟨a,am,rfl⟩ := List.mem_map.mp ag
        obtain ⟨b,bm,rfl⟩ := List.mem_map.mp ah
        rw [loss a am] at zg
        rw [loss b bm] at zh
        by_cases same : owner a=owner b
        · exact same
        · exact False.elim (disj a am b bm same z zg zh)
      · rw [show mask h=[] from ite_eq_right ah] at zh
        exact False.elim (List.not_mem_nil zh)
    · rw [show mask g=[] from ite_eq_right ag] at zg
      exact False.elim (List.not_mem_nil zg)
  obtain ⟨M⟩ := disjoint_masks_hall L R owner mask ln rn total one sep
  exact ⟨⟨M.pick,fun a => ⟨(M.legal a).1,by simpa only [←loss a.val a.property] using (M.legal a).2⟩,
    M.injective⟩⟩

end BHPT.SmallCore
