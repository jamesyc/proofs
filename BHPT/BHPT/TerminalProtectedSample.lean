module
public import BHPT.TerminalNormalizedReads

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

inductive RawStockLabel (v g : Nat)
  | masks (y : Fin v) (i j : Fin g)
  | paths (y x : Fin v)

def rawStockLabels (v g : Nat) : List (RawStockLabel v g) :=
  ((allSlots v g).flatMap fun t => (List.finRange g).map (RawStockLabel.masks t.2 t.1)) ++
    ((allSlots v v).map (fun t => RawStockLabel.paths t.2 t.1))

theorem raw_stock_label_mem (t : RawStockLabel v g) : t∈rawStockLabels v g := by
  cases t with
  | masks y i j =>
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨(i,y),mem_allSlots _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)
  | paths y x =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(x,y),mem_allSlots _,rfl⟩)

theorem raw_stock_label_budget (v2 : 2≤v) (small : g≤2*v) :
    (rawStockLabels v g).length≤v^6 := by
  have a := flatMap_length_bound (allSlots v g)
    (fun t => (List.finRange g).map (RawStockLabel.masks t.2 t.1)) g (fun _ _ => by simp)
  rw [slot_length] at a
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul_right v small) small
  have b : (g*v)*g≤4*v^3 := Nat.le_trans a2 (by simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
  have vv : 4≤v^2 := by simpa only [Nat.pow_two] using Nat.mul_le_mul v2 v2
  have h : 4*v^3≤v^5 := by
    have e := Nat.mul_le_mul_right (v^3) vv
    rwa [←Nat.pow_add] at e
  have h2 : v*v≤v^5 := by rw [←Nat.pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have s : (rawStockLabels v g).length≤2*v^5 := by
    simp only [rawStockLabels,List.length_append,List.length_map,slot_length]
    have l := Nat.le_trans (Nat.le_trans a b) h
    omega
  have h3 : 2*v^5≤v^6 := by
    rw [show v^6=v^5*v from Nat.pow_succ ..,Nat.mul_comm (v^5) v]
    exact Nat.mul_le_mul_right _ v2
  exact Nat.le_trans s h3

def RawStockLabel.terms : RawStockLabel v g→List (RangedRead (Address v g))
  | .masks y i j => protectedMaskTerms y i j (cleanMaskTips y)
  | .paths y x => if y=x then [] else protectedPathTerms y x (cleanPathTips y x)

theorem RawStockLabel.width (t : RawStockLabel v g) (a : Address v g) :
    addressWidth t.terms a≤1 := by
  cases t with
  | masks y i j => exact protected_mask_width y i j _ (clean_mask_nd y) _
  | paths y x =>
    change addressWidth (if y=x then [] else protectedPathTerms y x (cleanPathTips y x)) a≤1
    by_cases h : y=x
    · rw [ite_eq_left h]; change (0:Rat)≤1; decide
    · rw [ite_eq_right h]; exact protected_path_width y x _ (clean_path_nd y x) _

theorem RawStockLabel.total (t : RawStockLabel v g) :
    rangeTotal (allProtection v g) t.terms≤3*(v:Rat) := by
  cases t with
  | masks y i j =>
    have h := protected_mask_total (allProtection v g) (allProtection_nd _ _) y i j (cleanMaskTips y)
    have k := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (clean_mask_size y).2)
      (by decide : (0:Rat)≤3)
    exact Rat.le_trans h (by rwa [Rat.mul_comm (v:Rat) 3] at k)
  | paths y x =>
    change rangeTotal (allProtection v g) (if y=x then [] else protectedPathTerms y x (cleanPathTips y x))≤3*(v:Rat)
    by_cases eq : y=x
    · rw [ite_eq_left eq]; change (0:Rat)≤3*(v:Rat)
      exact Rat.mul_nonneg (by decide) Rat.natCast_nonneg
    · rw [ite_eq_right eq]
      have h := protected_path_total (allProtection v g) (allProtection_nd _ _) y x (cleanPathTips y x)
      have k := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (clean_path_size y x).2)
        (by decide : (0:Rat)≤2)
      exact Rat.le_trans h (Rat.le_trans k (by have q : 0≤(v:Rat) := Rat.natCast_nonneg; grind))

/-- One color-protection sample meets all paired masks and two-path
stocks on the complete host. We count protected bits before any
repair, so this is independent of a future orientation and matching. -/
theorem choose_protected_stock (p δ : Rat) (p0 : 0≤p) (p1 : p≤1) (δ0 : 0<δ) :
    ∃ N₀ : Nat,∀ v≥N₀,∀ g≤2*v,
      ∃ ω∈outcomes (allProtection v g),∀ t : RawStockLabel v g,
        -δ*(v:Rat)<scoreOf t.terms ω-expectation (fun _ => p) (allProtection v g) (scoreOf t.terms) ∧
        scoreOf t.terms ω-expectation (fun _ => p) (allProtection v g) (scoreOf t.terms)<δ*(v:Rat) := by
  obtain ⟨N₀,pass⟩ := initial_terminal_sample 6 4 δ (by decide) δ0
  refine ⟨N₀+2,?_⟩
  intro v hv g hg
  have v2 : 2≤v := by omega
  have v0 : 0<v := by omega
  let q := (v:Rat)⁻¹
  let e (t : RawStockLabel v g) := normalized_read_exposure (fun _ => p) (allProtection v g)
    t.terms v v0 1 3 (by decide) (by decide) (fun _ _ => p1)
    (fun a _ => t.width a) t.total
  obtain ⟨ω,hω,h⟩ := pass v (by omega) (allProtection v g) (fun _ => p)
    (rawStockLabels v g) (fun t ω => q*scoreOf t.terms ω) (fun t => (e t).width)
    (allProtection_nd _ _) (fun _ _ => ⟨p0,p1⟩) (raw_stock_label_budget v2 hg)
    (fun t _ a ha => by simpa only [q,Rat.div_def,show (1:Rat)+1*3=4 by grind] using (e t).each a ha)
    (fun t _ => by simpa only [q,Rat.div_def,show (1:Rat)+1*3=4 by grind] using (e t).square)
  refine ⟨ω,hω,?_⟩
  intro t
  have eq : expectation (fun _ => p) (allProtection v g) (fun w => q*scoreOf t.terms w) =
      q*expectation (fun _ => p) (allProtection v g) (scoreOf t.terms) := exp_scale ..
  have ⟨l,r⟩ := h t (raw_stock_label_mem t)
  rw [eq] at l r
  have vpos := Rat.natCast_pos.mpr v0
  have inv : q*(v:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt vpos)
  have ll := Rat.mul_lt_mul_of_pos_right l vpos
  have rr := Rat.mul_lt_mul_of_pos_right r vpos
  let a := scoreOf t.terms ω
  let b := expectation (fun _ => p) (allProtection v g) (scoreOf t.terms)
  have span : (q*a-q*b)*(v:Rat)=a-b := by
    have e : q*a-q*b=q*(a-b) := by grind
    rw [e,Rat.mul_assoc,Rat.mul_comm (a-b) (v:Rat),←Rat.mul_assoc,inv,Rat.one_mul]
  change -δ*(v:Rat)<(q*a-q*b)*(v:Rat) at ll
  change (q*a-q*b)*(v:Rat)<δ*(v:Rat) at rr
  rw [span] at ll rr
  exact ⟨ll,rr⟩

end BHPT.TerminalMoments
