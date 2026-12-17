module
public import BHPT.NibblePairRemoval

@[expose] public section

namespace BHPT.Nibble

open Binary Coins

structure Delta where
  before : Rat
  after : Rat
  disturbed : Bool
  fixed : disturbed=false → after=before

def productBefore (L : List Delta) : Rat := (L.map Delta.before).prod
def productAfter (L : List Delta) : Rat := (L.map Delta.after).prod

def firstOrder : List Delta→Rat
  | [] => 0
  | z::L => (z.after-z.before)*productBefore L+z.before*firstOrder L

def remainder (L : List Delta) : Rat := productAfter L-productBefore L-firstOrder L

theorem unchanged_product (L : List Delta) (zero : count L Delta.disturbed=0) :
    productAfter L=productBefore L ∧ firstOrder L=0 := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a L ih =>
    rw [cons_count] at zero
    cases h : a.disturbed
    · rw [ite_eq_right (show ¬a.disturbed=true by simp [h])] at zero
      have hz : count L Delta.disturbed=0 := by omega
      obtain ⟨p,g⟩ := ih hz
      have e := a.fixed h
      refine ⟨?_,?_⟩
      · change a.after*productAfter L=a.before*productBefore L
        rw [e,p]
      · simp [firstOrder,e,g,Rat.sub_self,Rat.zero_add]
    · rw [ite_eq_left h] at zero
      omega

theorem remainder_zero (L : List Delta) (few : count L Delta.disturbed≤1) :
    remainder L=0 := by
  induction L with
  | nil =>
    change (1:Rat)-1-0=0
    grind
  | cons a L ih =>
    rw [cons_count] at few
    cases h : a.disturbed
    · rw [ite_eq_right (show ¬a.disturbed=true by simp [h])] at few
      have hz : count L Delta.disturbed≤1 := by omega
      have z := ih hz
      have e := a.fixed h
      unfold remainder at *
      change a.after*productAfter L-a.before*productBefore L-
        ((a.after-a.before)*productBefore L+a.before*firstOrder L)=0
      rw [e]
      grind
    · rw [ite_eq_left h] at few
      have hz : count L Delta.disturbed=0 := by omega
      obtain ⟨p,g⟩ := unchanged_product L hz
      change a.after*productAfter L-a.before*productBefore L-
        ((a.after-a.before)*productBefore L+a.before*firstOrder L)=0
      rw [p,g]
      grind

def Box (a C : Rat) : Prop := -C≤a ∧ a≤C

theorem Box.add {a b A B : Rat} (ha : Box a A) (hb : Box b B) : Box (a+b) (A+B) :=
  ⟨by have h := rat_add_le ha.1 hb.1; grind,rat_add_le ha.2 hb.2⟩

theorem Box.neg {a C : Rat} (ha : Box a C) : Box (-a) C := by
  exact ⟨by have z := ha.2; grind,by have z := ha.1; grind⟩

theorem Box.sub {a b A B : Rat} (ha : Box a A) (hb : Box b B) : Box (a-b) (A+B) := by
  simpa only [Rat.sub_eq_add_neg] using ha.add hb.neg

theorem Box.mul_nonnegative {a b A B : Rat} (ha : Box a A) (hb : Box b B) (a0 : 0≤a)
    (B0 : 0≤B) : Box (a*b) (A*B) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hb.1 a0
  have h2 := Rat.mul_le_mul_of_nonneg_left hb.2 a0
  have h3 := Rat.mul_le_mul_of_nonneg_right ha.2 B0
  exact ⟨by grind,by grind⟩

theorem Box.mul {a b A B : Rat} (ha : Box a A) (hb : Box b B) : Box (a*b) (A*B) := by
  have B0 : 0≤B := by have h := hb.1; have k := hb.2; grind
  by_cases h : 0≤a
  · exact ha.mul_nonnegative hb h B0
  · have h' : 0≤-a := by grind
    have q := (ha.neg.mul_nonnegative hb h' B0).neg
    simpa only [Rat.neg_mul,Rat.neg_neg] using q

theorem term_boxes (L : List Delta) (C : Rat)
    (bound : ∀ z∈L, Box z.before C ∧ Box z.after C) :
    Box (productBefore L) (C^L.length) ∧ Box (productAfter L) (C^L.length) ∧
    Box (firstOrder L) (2*(L.length:Rat)*(C^L.length)) := by
  induction L with
  | nil =>
    change Box 1 (C^0) ∧ Box 1 (C^0) ∧ Box 0 (2*(0:Rat)*(C^0))
    simp only [Rat.pow_zero,Rat.mul_zero,Rat.zero_mul]
    exact ⟨⟨by decide,Rat.le_refl⟩,⟨by decide,Rat.le_refl⟩,⟨by grind,Rat.le_refl⟩⟩
  | cons a L ih =>
    let d := L.length
    have h := bound a (List.mem_cons_self ..)
    obtain ⟨u,v,m⟩ := ih (fun z hz => bound z (List.mem_cons_of_mem a hz))
    have h0 : C*C^d=C^(d+1) := by rw [Rat.pow_succ,Rat.mul_comm]
    have h1 : ((C+C)*C^d)+(C*(2*(d:Rat)*C^d))=2*(((d+1:Nat):Rat))*C^(d+1) := by
      rw [Rat.natCast_add,Rat.pow_succ]
      grind
    have x := h.1.mul u
    have y := h.2.mul v
    have z := ((h.2.sub h.1).mul u).add (h.1.mul m)
    rw [h0] at x y
    rw [h1] at z
    exact ⟨x,y,z⟩

/-- A bounded-rank product differs from its first-order formula only on
outcomes disturbing two or more positions, with an explicit size envelope. -/
theorem product_remainder_box (L : List Delta) (C : Rat)
    (bound : ∀ z∈L, Box z.before C ∧ Box z.after C) :
    Box (remainder L) (if 2≤count L Delta.disturbed then 2*((L.length:Rat)+1)*(C^L.length) else 0) := by
  by_cases h : 2≤count L Delta.disturbed
  · rw [ite_eq_left h]
    obtain ⟨u,v,m⟩ := term_boxes L C bound
    have k := (v.sub u).sub m
    have e : C^L.length+C^L.length+2*(L.length:Rat)*C^L.length=
        2*((L.length:Rat)+1)*C^L.length := by grind
    rw [e] at k
    exact k
  · have few : count L Delta.disturbed≤1 := by omega
    rw [ite_eq_right h,remainder_zero L few]
    exact ⟨by grind,Rat.le_refl⟩

end BHPT.Nibble
