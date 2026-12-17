module
public import BHPT.PathChestPressureWords

@[expose] public section

/-! Evaluate pressure observables under the same two-bit correlated
seven-word law that pays the exact diagonal quotas. -/

namespace BHPT.PathCase.StageG.RoleFrame
open BHPT.Coins BHPT.Nibble EFlip

def bitMean (C : CenterLaw) (a z : Bool) (F : SevenWord → Rat) : Rat :=
  (patterns.map fun x => (C.pair x.1 x.2.1/16) * F (ofBits a z x.1 x.2.1 x.2.2)).sum

def row16 (a z u w : Bool) (F : SevenWord → Rat) :=
  ((List.finRange 16).map fun i => F (ofBits a z u w i)).sum

variable (C : CenterLaw) (a z : Bool)
theorem bit_mean_rows (F : SevenWord → Rat) :
    bitMean C a z F =
      C.bothMinus/16 * row16 a z false false F +
      C.minusPlus/16 * row16 a z false true F +
      C.plusMinus/16 * row16 a z true false F +
      C.bothPlus/16 * row16 a z true true F := by
  simp only [bitMean,patterns,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.sum_append,List.map_map,Function.comp_def,rat_sum_map_scale,
    row16,CenterLaw.pair]
  grind only

theorem bit_mean_add (F H : SevenWord → Rat) :
    bitMean C a z (fun W => F W + H W) = bitMean C a z F + bitMean C a z H := by
  unfold bitMean
  simp only [Rat.mul_add,rat_sum_map_add]

theorem bit_mean_scale (c : Rat) (F : SevenWord → Rat) :
    bitMean C a z (fun W => c * F W) = c * bitMean C a z F := by
  unfold bitMean
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  grind only

theorem bit_mean_const (c : Rat) : bitMean C a z (fun _ => c) = c := by
  rw [bit_mean_rows]
  simp only [row16,rat_sum_const,List.length_finRange]
  have h := congrArg (fun q : Rat => q*c) C.mass
  grind only

private theorem from_same (F : SevenWord → Rat) (x : Rat)
    (h : ∀ u w,row16 a z u w F=x) : bitMean C a z F=x/16 := by
  rw [bit_mean_rows,h,h,h,h]
  have e := congrArg (fun q : Rat => q*x) C.mass
  grind only

theorem one_left_mean (s : Bool) : bitMean C a z (fun W => one s W.a1)=1/2 := by
  have eq : ∀ u w,row16 a z u w (fun W => one s W.a1)=8 := by
    have q : ∀ t,row16 false false false false (fun W => one t W.a1)=8 := by decide +kernel
    intro u w; exact q s
  exact (from_same C a z _ _ eq).trans (by grind only)

theorem one_right_mean (s : Bool) : bitMean C a z (fun W => one s W.a6)=1/2 := by
  have eq : ∀ u w,row16 a z u w (fun W => one s W.a6)=8 := by
    have q : ∀ t,row16 false false false false (fun W => one t W.a6)=8 := by decide +kernel
    intro u w; exact q s
  exact (from_same C a z _ _ eq).trans (by grind only)

theorem two_left_mean (s t : Bool) : bitMean C a z (fun W => two s t W.a1 W.a2)=1/4 := by
  have eq : ∀ u w,row16 a z u w (fun W => two s t W.a1 W.a2)=4 := by
    have q : ∀ s t,row16 false false false false (fun W => two s t W.a1 W.a2)=4 := by decide +kernel
    intro u w; exact q s t
  exact (from_same C a z _ _ eq).trans (by grind only)

theorem two_right_mean (s t : Bool) : bitMean C a z (fun W => two s t W.a5 W.a6)=1/4 := by
  have eq : ∀ u w,row16 a z u w (fun W => two s t W.a5 W.a6)=4 := by
    have q : ∀ s t,row16 false false false false (fun W => two s t W.a5 W.a6)=4 := by decide +kernel
    intro u w; exact q s t
  exact (from_same C a z _ _ eq).trans (by grind only)

def innerAll (s t : Bool) (W : SevenWord) := insideFive s t W + insideFive t s W

private theorem interior_row (u w s t : Bool) :
    row16 a z u w (innerAll s t) =
      16 + 8*(one s w + one t w + one s u + one t u) +
        16*(two s t u w + two t s u w) := by
  have z : ∀ u w s t, row16 false false u w (innerAll s t) =
      16 + 8*(one s w + one t w + one s u + one t u) +
        16*(two s t u w + two t s u w) := by decide +kernel
  exact z u w s t

def coreRate (fm fp : Rat) : Option Bool → Rat
  | none => 5-fm-fp
  | some false => 2*fm
  | some true => 2*fp

theorem core_sym_mean (fm fp : Rat) (m : 123/100≤fm ∧ fm≤127/100)
    (p : 123/100≤fp ∧ fp≤127/100) (s t : Bool) :
    bitMean (CenterLaw.ofDemand fm fp m p) a z (innerAll s t) =
      coreRate fm fp (if s=t then some s else none) := by
  rw [bit_mean_rows]
  simp only [interior_row,CenterLaw.ofDemand]
  cases s <;> cases t <;> simp [one,two,indicator,coreRate,EFlip.rate] <;> grind only

noncomputable def rawPins (R : RoleFrame) := tally R.fromOld + tally R.intoOld
noncomputable def rawDrift (R : RoleFrame) (d : Rat) :=
  R.adjError d R.firstHit + R.adjError d R.secondHit

theorem pins_mean (R : RoleFrame) : bitMean C a z R.pins = R.rawPins / 2 := by
  unfold pins rawPins
  rw [bit_mean_add,bit_mean_scale,bit_mean_scale,one_left_mean,one_right_mean]
  grind only

theorem drift_mean (R : RoleFrame) (d : Rat) : bitMean C a z (R.drift d) = R.rawDrift d / 4 := by
  unfold drift rawDrift
  rw [bit_mean_add,bit_mean_scale,bit_mean_scale,two_left_mean,two_right_mean]
  grind only

end BHPT.PathCase.StageG.RoleFrame
