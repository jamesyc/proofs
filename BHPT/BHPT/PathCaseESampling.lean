module
public import BHPT.PathCaseEMean
public import BHPT.PathCaseDPairLaws
public import BHPT.PathCaseWeightedSplit

@[expose] public section

/-! The correlated E-side experiment on genuine original path IDs.
Four fair end bits and the two central bits are represented by one
product tape, with an independent conditional coin for each possible
value of the first center. Only the selected conditional bit is read. -/

namespace BHPT.PathCase.EFlip
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments

structure CenterLaw where
  bothMinus : Rat
  minusPlus : Rat
  plusMinus : Rat
  bothPlus : Rat
  positive : 0<bothMinus ∧ 0<minusPlus ∧ 0<plusMinus ∧ 0<bothPlus
  mass : bothMinus+minusPlus+plusMinus+bothPlus=1

namespace CenterLaw

def ofDemand (fm fp : Rat) (m : 123/100≤fm ∧ fm≤127/100)
    (p : 123/100≤fp ∧ fp≤127/100) : CenterLaw where
  bothMinus := rate fm fp false false
  minusPlus := rate fm fp false true
  plusMinus := rate fm fp true false
  bothPlus := rate fm fp true true
  positive := ⟨by have h := (rate_bounds fm fp m p false false).1; grind,
    by have h := (rate_bounds fm fp m p false true).1; grind,
    by have h := (rate_bounds fm fp m p true false).1; grind,
    by have h := (rate_bounds fm fp m p true true).1; grind⟩
  mass := rate_mass fm fp

variable (C : CenterLaw)

def pair : Bool → Bool → Rat
  | false,false => C.bothMinus
  | false,true => C.minusPlus
  | true,false => C.plusMinus
  | true,true => C.bothPlus

def marginal : Rat := C.plusMinus+C.bothPlus

def given : Bool→Rat
  | false => C.minusPlus/(C.bothMinus+C.minusPlus)
  | true => C.bothPlus/(C.plusMinus+C.bothPlus)

theorem joint (a b : Bool) :
    prescribedWeight C.marginal (some a) * prescribedWeight (C.given a) (some b)=C.pair a b := by
  have m0 : 0<C.bothMinus+C.minusPlus := by have a := C.positive.1; have b := C.positive.2.1; grind
  have p0 : 0<C.plusMinus+C.bothPlus := by have a := C.positive.2.2.1; have b := C.positive.2.2.2; grind
  have rm := Rat.div_mul_cancel (a:=C.minusPlus) (Rat.ne_of_gt m0)
  have rp := Rat.div_mul_cancel (a:=C.bothPlus) (Rat.ne_of_gt p0)
  have total := C.mass
  cases a <;> cases b <;> simp only [marginal,given,pair,prescribedWeight]
  all_goals grind

theorem given_legal (b : Bool) : 0≤C.given b ∧ C.given b≤1 := by
  have m0 : 0<C.bothMinus+C.minusPlus := by have a := C.positive.1; have b := C.positive.2.1; grind
  have p0 : 0<C.plusMinus+C.bothPlus := by have a := C.positive.2.2.1; have b := C.positive.2.2.2; grind
  have ml : 0≤C.minusPlus/(C.bothMinus+C.minusPlus) :=
    Rat.mul_nonneg (Rat.le_of_lt C.positive.2.1) (Rat.le_of_lt (Rat.inv_pos.mpr m0))
  have pl : 0≤C.bothPlus/(C.plusMinus+C.bothPlus) :=
    Rat.mul_nonneg (Rat.le_of_lt C.positive.2.2.2) (Rat.le_of_lt (Rat.inv_pos.mpr p0))
  have rm := Rat.div_mul_cancel (a:=C.minusPlus) (Rat.ne_of_gt m0)
  have rp := Rat.div_mul_cancel (a:=C.bothPlus) (Rat.ne_of_gt p0)
  cases b
  · refine ⟨ml,Rat.le_of_mul_le_mul_right ?_ m0⟩
    change (C.minusPlus/(C.bothMinus+C.minusPlus))*(C.bothMinus+C.minusPlus)≤
      (1:Rat)*(C.bothMinus+C.minusPlus)
    have h := C.positive.1
    grind
  · refine ⟨pl,Rat.le_of_mul_le_mul_right ?_ p0⟩
    change (C.bothPlus/(C.plusMinus+C.bothPlus))*(C.plusMinus+C.bothPlus)≤
      (1:Rat)*(C.plusMinus+C.bothPlus)
    have h := C.positive.2.2.1
    grind

def bit (i : Fin 7) : Rat :=
  if i.val=4 then C.marginal
  else if i.val=5 then C.given false
  else if i.val=6 then C.given true
  else 1/2

theorem bit_legal (i : Fin 7) : 0≤C.bit i ∧ C.bit i≤1 := by
  unfold bit
  split
  · unfold marginal
    have a := C.mass
    have h := C.positive
    constructor <;> grind
  · split
    · exact C.given_legal false
    · split
      · exact C.given_legal true
      · grind

@[simp] theorem zero_bit : C.bit 0=1/2 := rfl
@[simp] theorem one_bit : C.bit 1=1/2 := rfl
@[simp] theorem two_bit : C.bit 2=1/2 := rfl
@[simp] theorem three_bit : C.bit 3=1/2 := rfl
@[simp] theorem main_bit : C.bit 4=C.marginal := rfl
@[simp] theorem conditional_bit (b : Bool) : C.bit (if b then 6 else 5)=C.given b := by cases b <;> rfl

end CenterLaw

abbrev SideBit (j : Nat) := DPair.Address j 7

def fourIndex (x₀ x₁ x₂ x₃ : Bool) : Fin 16 :=
  ⟨(if x₀ then 1 else 0)+(if x₁ then 2 else 0)+(if x₂ then 4 else 0)+(if x₃ then 8 else 0),by
    cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> decide⟩

theorem fourIndex_bits (a b c d : Bool) :
    (fourIndex a b c d).val.testBit 0=a ∧
    (fourIndex a b c d).val.testBit 1=b ∧
    (fourIndex a b c d).val.testBit 2=c ∧
    (fourIndex a b c d).val.testBit 3=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def realizeWord {j : Nat} (a z : Bool) (ω : SideBit j→Bool) (i : Fin j) : SevenWord :=
  let t := fourIndex (ω (i,0)) (ω (i,1)) (ω (i,2)) (ω (i,3))
  let u := ω (i,4)
  ofBits a z u (ω (i,if u then 6 else 5)) t

def reads {j : Nat} (i : Fin j) (u w : Bool) (t : Fin 16) : List (SideBit j×Bool) :=
  [((i,0),t.val.testBit 0),((i,1),t.val.testBit 1),((i,2),t.val.testBit 2),((i,3),t.val.testBit 3),
    ((i,4),u),((i,if u then 6 else 5),w)]

theorem reads_nodup {j : Nat} (i : Fin j) (u w : Bool) (t : Fin 16) :
    ((reads i u w t).map Prod.fst).Nodup := by
  let r := ((reads i u w t).map Prod.fst).map Prod.snd
  have h : r.Nodup := by
    change ([0,1,2,3,4,if u then 6 else 5]:List (Fin 7)).Nodup
    cases u <;> decide
  exact (List.pairwise_map.mp h).imp (fun ne eq => ne (congrArg Prod.snd eq))

theorem takes_reads {j : Nat} (i : Fin j) (u w : Bool) (t : Fin 16) (ω : SideBit j→Bool) :
    takes (reads i u w t) ω=true ↔
      ω (i,0)=t.val.testBit 0 ∧ ω (i,1)=t.val.testBit 1 ∧
      ω (i,2)=t.val.testBit 2 ∧ ω (i,3)=t.val.testBit 3 ∧
      ω (i,4)=u ∧ ω (i,if u then 6 else 5)=w := by
  simp only [reads,takes,List.all_cons,List.all_nil,Bool.and_eq_true,validBit,beq_iff_eq,and_true]
  grind

theorem exact_word {j : Nat} (i : Fin j) (a z u w : Bool) (t : Fin 16) (ω : SideBit j→Bool)
    (h : takes (reads i u w t) ω=true) :
    realizeWord a z ω i=ofBits a z u w t := by
  obtain ⟨i0,i1,i2,i3,i4,iw⟩ := (takes_reads i u w t ω).mp h
  unfold realizeWord
  simp only [i4,iw]
  have bits := fourIndex_bits (ω (i,0)) (ω (i,1)) (ω (i,2)) (ω (i,3))
  simp only [ofBits,bits.1,bits.2.1,bits.2.2.1,bits.2.2.2]
  simp only [i0,i1,i2,i3]

theorem word_mean {j : Nat} (C : CenterLaw) (i : Fin j) (u w : Bool) (t : Fin 16) :
    expectation (fun a : SideBit j => C.bit a.2) (DPair.addresses j 7)
      (fun ω => indicator (takes (reads i u w t) ω)) = C.pair u w/16 := by
  rw [joint_event (fun a : SideBit j => C.bit a.2) (DPair.addresses j 7) _
    DPair.addresses_nodup (reads_nodup i u w t) (fun a _ => DPair.mem_addresses a)]
  have h := C.joint u w
  have half (a : Bool) : prescribedWeight (1/2:Rat) (some a)=1/2 := by
    cases a <;> simp only [prescribedWeight] <;> grind
  simp only [reads,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,CenterLaw.zero_bit,
    CenterLaw.one_bit,CenterLaw.two_bit,CenterLaw.three_bit,CenterLaw.main_bit,CenterLaw.conditional_bit,half]
  grind

end BHPT.PathCase.EFlip
