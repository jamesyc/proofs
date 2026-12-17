module
public import BHPT.DegreeLedger

@[expose] public section

/-! Finite counting tools for the deterministic binary terminal switch. -/
namespace BHPT.Binary

def count (L : List α) (f : α → Bool) : Nat := (L.filter f).length

theorem cons_count (L : List α) (f : α → Bool) (a : α) :
    count (a::L) f = (if f a then 1 else 0)+count L f := by
  unfold count
  cases h : f a <;> simp [h] <;> omega

theorem count_append (L R : List α) (f : α → Bool) :
    count (L++R) f = count L f + count R f := by simp [count,List.filter_append]

theorem count_or_le (L : List α) (p q : α → Bool) :
    count L (fun a => p a || q a) ≤ count L p + count L q := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a A ih =>
    simp only [cons_count]
    cases h : p a <;> cases h' : q a <;> simp [h,h'] at * <;> omega

theorem count_of_subset {L R : List α} (hL : L.Nodup) (sub : L ⊆ R) (f : α → Bool) :
    count L f ≤ count R f := by
  apply List.Nodup.length_le_of_subset (hL.filter f)
  intro a ha
  have h := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨sub h.1,h.2⟩

theorem uncounted_exists (L : List α) (f : α → Bool) (strict : count L f < L.length) :
    ∃ a∈L, f a = false := by
  classical
  apply Classical.byContradiction
  intro no
  apply Nat.ne_of_lt strict
  apply List.length_filter_eq_length_iff.mpr
  intro a ha
  cases h : f a
  · exact False.elim (no ⟨a,ha,h⟩)
  · rfl

theorem eq_of_nodup_key (L : List α) (key : α → β) (h : (L.map key).Nodup)
    {a b : α} (ha : a∈L) (hb : b∈L) (e : key a = key b) : a = b := by
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < (L.map key).length := by simpa using hi
  have hj' : j < (L.map key).length := by simpa using hj
  have he : (L.map key)[i]'hi' = (L.map key)[j]'hj' := by simp [ei,ej,e]
  have ij := h.eq_of_getElem_eq hi' hj' he
  subst j
  exact ei.symm.trans ej

theorem nodup_key_of_injective_on (L : List α) (key : α → β) (h : L.Nodup)
    (inj : ∀ {a b}, a∈L → b∈L → key a = key b → a = b) :
    (L.map key).Nodup :=
  List.pairwise_map.mpr (h.imp_of_mem fun ha hb ne e => ne (inj ha hb e))

theorem injective_image_le (L : List α) (R : List β) (key : α → β) (nd : L.Nodup)
    (inj : ∀ {a b}, a∈L → b∈L → key a = key b → a = b)
    (range : ∀ a∈L, key a∈R) : L.length ≤ R.length := by
  have h := (nodup_key_of_injective_on L key nd inj).length_le_of_subset
    (l₂ := R) (fun {y} hm => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact range a ha)
  simpa only [List.length_map] using h

def load [DecidableEq β] (L : List α) (key : α → β) (b : β) : Nat :=
  count L (fun a => decide (key a=b))

theorem load_cons [DecidableEq β] (L : List α) (key : α → β) (b : β) (a : α) :
    load (a::L) key b = (if key a=b then 1 else 0)+load L key b := by
  simp only [load, cons_count, decide_eq_true_eq]

theorem sum_load_le [DecidableEq β] (L : List α) (key : α → β) (K : List β)
    (unique : K.Nodup) : (K.map (load L key)).sum ≤ L.length := by
  induction L with
  | nil =>
    change (K.map (fun _ => 0)).sum ≤ 0
    simp [DegreeLedger.sum_map_const]
  | cons a A ih =>
    have e : load (a::A) key = (fun x => (if key a=x then 1 else 0)+load A key x) := funext (load_cons A key · a)
    rw [e,Graph.sum_map_add,List.length_cons]
    have hc : (K.filter (fun x => decide (key a=x))).length ≤ 1 := by
      have hd : (K.filter (fun x => decide (key a=x))).Nodup := unique.filter _
      have h := hd.length_le_of_subset
        (l₂ := [key a]) (fun {y} hy => by
          have e : key a=y := of_decide_eq_true (List.mem_filter.mp hy).2
          simp [e])
      exact h
    have h1 := DegreeLedger.count_eq_length_filter K (fun x => decide (key a=x))
    simp only [DegreeLedger.count,decide_eq_true_eq] at h1
    omega

/-- High-load names cannot be too numerous, counting actual used slots
rather than candidate assignments. -/
theorem heavy_load_count [DecidableEq β] (L : List α) (key : α → β)
    (K : List β) (unique : K.Nodup) (f b : Nat)
    (budget : L.length < f*(b+1)) :
    count K (fun x => decide (f ≤ load L key x)) ≤ b := by
  let W := K.filter (fun x => decide (f ≤ load L key x))
  have hW : W.Nodup := unique.filter _
  have hu := sum_load_le L key W hW
  have hl := DegreeLedger.sum_map_le W (fun _ => f) (load L key) (fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2)
  rw [DegreeLedger.sum_map_const] at hl
  apply Nat.le_of_not_gt
  intro h
  have h' : b+1 ≤ W.length := h
  have hg := Nat.mul_le_mul_left f h'
  omega

def complement [DecidableEq α] (A taken : List α) : List α :=
  A.filter fun a => !decide (a∈taken)

theorem complement_partition [DecidableEq α] {A taken : List α}
    (aNd : A.Nodup) (tNd : taken.Nodup) (sub : taken ⊆ A) :
    (taken++complement A taken).Perm A := by
  let p : α → Bool := fun e => decide (e∈taken)
  have perm : taken.Perm (A.filter p) := (List.perm_ext_iff_of_nodup tNd (aNd.filter p)).mpr
    (fun e => ⟨fun h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩,
      fun h => of_decide_eq_true (List.mem_filter.mp h).2⟩)
  exact (perm.append_right _).trans (List.filter_append_perm p A)

theorem load_append [DecidableEq β] (L R : List α) (key : α → β) (x : β) :
    load (L++R) key x = load L key x+load R key x :=
  count_append _ _ _

end BHPT.Binary
