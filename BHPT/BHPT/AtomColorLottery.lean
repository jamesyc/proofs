module
public import BHPT.AtomReadProducts
public import BHPT.TerminalWeightedMeans

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble TerminalMoments

/-- A finite post-pin color lottery. Terminal protection is prepaid
before splitting the unprotected vacant part into disjoint colors. -/
structure ColorStock (c : Nat) where
  terminal : Fin c
  wanted : Fin c→Rat
  protMass : Rat
  idealVacant : Rat
  prot0 : 0≤protMass
  denom_pos : 0<idealVacant-protMass
  wanted_nonneg : ∀ a,0≤wanted a
  terminal_room : protMass≤wanted terminal
  total_room : ((List.finRange c).map wanted).sum≤idealVacant

def ColorStock.prepaid (B : ColorStock c) (a : Fin c) : Rat :=
  if a=B.terminal then B.protMass else 0

def ColorStock.onOrdinary (B : ColorStock c) (a : Fin c) : Rat :=
  (B.wanted a-B.prepaid a)/(B.idealVacant-B.protMass)

def ColorStock.residual (B : ColorStock c) : Rat :=
  1-((List.finRange c).map B.onOrdinary).sum

theorem prepaid_total (B : ColorStock c) :
    ((List.finRange c).map B.prepaid).sum=B.protMass := by
  have p : ((List.finRange c).filter (fun a => decide (a=B.terminal))).Perm [B.terminal] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr (fun a => by simp)
  have eu : B.prepaid=fun a => if decide (a=B.terminal) then B.protMass else 0 := by
    funext a
    simp only [ColorStock.prepaid,decide_eq_true_eq]
  rw [eu,←sum_filter_as_ite,rat_sum_perm p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

theorem ordinary_color_nonneg (B : ColorStock c) (a : Fin c) : 0≤B.onOrdinary a := by
  have q : B.prepaid a≤B.wanted a := by
    unfold ColorStock.prepaid
    split
    · rename_i e; rw [e]; exact B.terminal_room
    · exact B.wanted_nonneg _
  exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr B.denom_pos))

theorem ordinary_color_mass (B : ColorStock c) : ((List.finRange c).map B.onOrdinary).sum≤1 := by
  have e : B.onOrdinary=fun a => (B.idealVacant-B.protMass)⁻¹*(B.wanted a-B.prepaid a) := by
    funext a
    exact Rat.mul_comm ..
  rw [e,rat_sum_map_scale,rat_sum_map_sub,prepaid_total]
  have h : ((List.finRange c).map B.wanted).sum-B.protMass≤B.idealVacant-B.protMass := by
    have t := B.total_room
    grind
  have s := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr B.denom_pos))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt B.denom_pos)] at s
  exact s

theorem ordinary_color_probability (B : ColorStock c) (a : Fin c) :
    0≤B.onOrdinary a ∧ B.onOrdinary a≤1 :=
  ⟨ordinary_color_nonneg B a,
    Rat.le_trans (one_mem_le_sum _ _ (fun a _ => ordinary_color_nonneg B a) (List.mem_finRange a))
      (ordinary_color_mass B)⟩

def ColorStock.full (B : ColorStock c) : Option (Fin c)→Rat
  | none => B.residual
  | some a => B.onOrdinary a

theorem color_lottery_valid (B : ColorStock c) :
    (∀ x,0≤B.full x) ∧
      (((none : Option (Fin c))::(List.finRange c).map some).map B.full).sum=1 := by
  constructor
  · intro x
    cases x with
    | some a => exact ordinary_color_nonneg B a
    | none =>
      have h := ordinary_color_mass B
      change 0≤1-((List.finRange c).map B.onOrdinary).sum
      grind
  · change B.residual+(((List.finRange c).map some).map B.full).sum=1
    rw [List.map_map]
    change 1-((List.finRange c).map B.onOrdinary).sum+
      ((List.finRange c).map B.onOrdinary).sum=1
    exact Rat.sub_add_cancel

def ColorStock.achieved (B : ColorStock c) (realVacant : Rat) (a : Fin c) : Rat :=
  B.prepaid a+(realVacant-B.protMass)*B.onOrdinary a

theorem color_ideal_identity (B : ColorStock c) (a : Fin c) :
    B.achieved B.idealVacant a=B.wanted a := by
  unfold ColorStock.achieved ColorStock.onOrdinary
  rw [Rat.mul_comm (B.idealVacant-B.protMass),Rat.div_mul_cancel (Rat.ne_of_gt B.denom_pos)]
  grind

theorem color_error_identity (B : ColorStock c) (a : Fin c) (realVacant : Rat) :
    B.achieved realVacant a-B.wanted a=(realVacant-B.idealVacant)*B.onOrdinary a := by
  rw [←color_ideal_identity B a]
  unfold ColorStock.achieved
  grind

/-- The realized vacancy error is not multiplied by the number of
available colors, or by any later atom-size constant. -/
theorem color_error_bound (B : ColorStock c) (a : Fin c) (realVacant E : Rat) (E0 : 0≤E)
    (close : -E≤realVacant-B.idealVacant ∧ realVacant-B.idealVacant≤E) :
    -E≤B.achieved realVacant a-B.wanted a ∧ B.achieved realVacant a-B.wanted a≤E := by
  rw [color_error_identity]
  have f := ordinary_color_probability B a
  have l := Rat.mul_le_mul_of_nonneg_right close.1 f.1
  have h := Rat.mul_le_mul_of_nonneg_right close.2 f.1
  have upper := Rat.mul_le_mul_of_nonneg_left f.2 E0
  rw [Rat.mul_one] at upper
  exact ⟨by grind,Rat.le_trans h upper⟩

end BHPT.AtomPrep
