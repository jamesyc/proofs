module
public import BHPT.TerminalProtectedBudget

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

/-- The stock uses fresh complete-host protection bits, not metadata
about the eventually retained graph. -/
def allProtection (v g : Nat) : List (Address v g) := allAddresses (Edge.graphComplete v) g

theorem allProtection_mem (a : Address v g) : a∈allProtection v g := by
  cases a with
  | inl e => exact allAddr_edge (Edge.mem_complete e)
  | inr q => exact allAddr_slot _ q

theorem allProtection_nd (v g : Nat) : (allProtection v g).Nodup := allAddr_nd _ g

def rawPathTips (y x : Fin v) : List (Fin v) :=
  (List.finRange v).filter fun z => decide (z≠y ∧ z≠x)

def rawMaskTips (y : Fin v) : List (Fin v) :=
  (List.finRange v).filter fun z => decide (z≠y)

def cleanPathTips (y x : Fin v) : List (CleanPathTip y x) :=
  (rawPathTips y x).attach.map fun z => by
    have h : z.val∈((List.finRange v).filter fun t => decide (t≠y ∧ t≠x)) := z.property
    have d : decide (z.val≠y ∧ z.val≠x)=true := (List.mem_filter.mp h).2
    exact ⟨z.val,of_decide_eq_true d⟩

def cleanMaskTips (y : Fin v) : List (CleanMaskTip y) :=
  (rawMaskTips y).attach.map fun z => by
    have h : z.val∈((List.finRange v).filter fun t => decide (t≠y)) := z.property
    have d : decide (z.val≠y)=true := (List.mem_filter.mp h).2
    exact ⟨z.val,of_decide_eq_true d⟩

private theorem attached_nodup {S : List β} (nd : S.Nodup) : S.attach.Nodup := by
  have e : (S.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  exact List.Pairwise.of_map Subtype.val (fun _ _ ne h => ne (congrArg Subtype.val h)) e

theorem clean_path_nd (y x : Fin v) : (cleanPathTips y x).Nodup := by
  unfold cleanPathTips
  apply nodup_key_of_injective_on
  · apply attached_nodup
    exact (List.nodup_finRange _).filter _
  · intro z t _ _ e
    exact Subtype.ext (congrArg (fun u : CleanPathTip y x => u.val) e)

theorem clean_mask_nd (y : Fin v) : (cleanMaskTips y).Nodup := by
  unfold cleanMaskTips
  apply nodup_key_of_injective_on
  · apply attached_nodup
    exact (List.nodup_finRange _).filter _
  · intro z t _ _ e
    exact Subtype.ext (congrArg (fun u : CleanMaskTip y => u.val) e)

theorem clean_path_size (y x : Fin v) : v-2≤(cleanPathTips y x).length ∧ (cleanPathTips y x).length≤v := by
  let t : Fin v→Bool := fun z => decide (z≠y ∧ z≠x)
  let L := List.finRange v
  have σ := (List.filter_append_perm t L).length_eq
  simp only [List.length_append,L,List.length_finRange] at σ
  have pay : (L.filter (fun z => !t z)).length≤[y,x].length := by
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter (fun z => !t z))
    intro z hz
    have h : (!t z)=true := (List.mem_filter.mp hz).2
    by_cases e₁ : z=y
    · simp [e₁]
    by_cases e₂ : z=x
    · simp [e₂]
    simp [t,e₁,e₂] at h
  simp only [List.length_cons,List.length_nil] at pay
  rw [cleanPathTips,List.length_map,List.length_attach]
  change v-2≤(L.filter t).length ∧ (L.filter t).length≤v
  simp only [L] at pay ⊢
  omega

theorem clean_mask_size (y : Fin v) : v-1≤(cleanMaskTips y).length ∧ (cleanMaskTips y).length≤v := by
  let t : Fin v→Bool := fun z => decide (z≠y)
  let L := List.finRange v
  have σ := (List.filter_append_perm t L).length_eq
  simp only [List.length_append,L,List.length_finRange] at σ
  have pay : (L.filter (fun z => !t z)).length≤[y].length := by
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter (fun z => !t z))
    intro z hz
    have h : (!t z)=true := (List.mem_filter.mp hz).2
    simp [t] at h
    simpa only [List.mem_singleton] using h
  simp only [List.length_singleton] at pay
  rw [cleanMaskTips,List.length_map,List.length_attach]
  change v-1≤(L.filter t).length ∧ (L.filter t).length≤v
  simp only [L] at pay ⊢
  omega

theorem protected_complete_path_mean (p : Rat) (p0 : 0≤p)
    (y x : Fin v) (xy : y≠x) :
    ((v-2:Nat):Rat)*p^2≤expectation (fun _ => p) (allProtection v g)
      (scoreOf (protectedPathTerms y x (cleanPathTips y x))) := by
  rw [protected_path_mean _ (allProtection_nd _ _) p y x xy _ (fun _ _ a _ => allProtection_mem a)]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (clean_path_size y x).1) (Rat.pow_nonneg p0)

theorem protected_complete_mask_mean (p : Rat) (p0 : 0≤p) (p1 : p≤1)
    (y : Fin v) (i j : Fin g) :
    ((v-1:Nat):Rat)*p^3≤expectation (fun _ => p) (allProtection v g)
      (scoreOf (protectedMaskTerms y i j (cleanMaskTips y))) := by
  rw [protected_mask_mean _ (allProtection_nd _ _) p y i j _ (fun _ _ a _ => allProtection_mem a)]
  have h : p^3≤p^(if i=j then 2 else 3) := by
    split
    · have h := Rat.mul_le_mul_of_nonneg_left p1 (Rat.pow_nonneg (n := 2) p0)
      rwa [Rat.mul_one,←Rat.pow_succ] at h
    · exact Rat.le_refl
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (clean_mask_size y).1) (Rat.pow_nonneg p0))
    (Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg))

end BHPT.TerminalMoments
