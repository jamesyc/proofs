module
public import BHPT.AtomBulkFinishNoProbe

@[expose] public section

/-! # Public predecessor and one-extra-edge programmes

The rate fields here refer to the paid dyadic stock. An arbitrary
unused color may have zero desired mass. We charge only the one
extra color used by the ordinary geometry, and zero the coefficients
of the other colors.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor BulkPattern
variable {v g c r : Nat} {C a β : Rat} {P : NativeAnchorPaint v g c}
    {t : Fin c} {Q : Name v g→Name v g→Prop}

structure BulkSpokes (P : NativeAnchorPaint v g c) (t : Fin c) (C a : Rat) : Prop where
  v0 : 0<v
  one : 1≤C
  positive : 0<a
  cap : a⁻¹≤C
  base : ∀ y,Box (P.base y) C
  slot : ∀ i y,P.staticSlot i y=true→a≤(P.stock (guestSlotPort i y)).wanted P.slotColor
  direct : ∀ e,P.staticEdge e=true→a≤(P.stock (physicalPort e)).wanted P.directColor
  extra : ∀ e,P.staticEdge e=true→a≤(P.stock (physicalPort e)).wanted t

namespace BulkSpokes
variable (S : BulkSpokes P t C a)

def limit (v : Nat) (C β : Rat) : Rat := C^5*(β*C)/(v:Rat)

include S in
theorem C0 : 0≤C := Rat.le_trans (by decide) S.one

include S in
theorem limit0 (b0 : 0≤β) : 0≤limit v C β :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg S.C0) (Rat.mul_nonneg b0 S.C0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr S.v0)))

include S in
theorem slotBox (i : Fin g) (y : Fin v) (m : P.staticSlot i y=true) :
    Box (P.withInverseDensities.slotScale i y) C :=
  @NativeAnchorPaint.inverse_room v g c P C a _ S.positive (S.slot i y m) S.cap

include S in
theorem directBox (x y : Fin v) (m : P.queryEdge x y=true) :
    Box (P.withInverseDensities.queryScale x y) C := by
  by_cases ne : x≠y
  · rw [NativeAnchorPaint.queryEdge,dite_eq_left ne] at m
    rw [NativeAnchorPaint.queryScale,dite_eq_left ne]
    exact @NativeAnchorPaint.inverse_room v g c P C a _ S.positive (S.direct _ m) S.cap
  rw [NativeAnchorPaint.queryEdge,dite_eq_right ne] at m
  cases m

include S in
theorem extraBox (x y : Fin v) (m : P.queryEdge x y=true) :
    Box (P.withInverseDensities.probeScale t x y) C := by
  by_cases ne : x≠y
  · rw [NativeAnchorPaint.queryEdge,dite_eq_left ne] at m
    rw [NativeAnchorPaint.probeScale,dite_eq_left ne]
    exact @NativeAnchorPaint.inverse_room v g c P C a _ S.positive (S.extra _ m) S.cap
  rw [NativeAnchorPaint.queryEdge,dite_eq_right ne] at m
  cases m

def rate (t : Fin c) (f : Fin v→Rat) : ProbeLedger v g c :=
  fun _ _ _ k => if k=t then f else fun _ => 0

variable (Q : Name v g→Name v g→Prop) (r : Nat) (f : Fin v→Rat)
    (b0 : 0≤β) (cost : ∀ u,Box (f u) β)

include S b0 cost in
theorem small : ∀ i D y,Box (P.withInverseDensities.queryCoeff
    (P.withInverseDensities.shortInk (fixedQueryWindow Q r) (fun _ _ => f) i D) i D y)
    (limit v C β) := by
  apply P.withInverseDensities.short_ink_room _ _ _ (S.limit0 b0)
  intro i D y short legal
  have raw := P.withInverseDensities.legal_short_coeff (fixedQueryWindow Q r i D) i D y f
    S.v0 legal short C β S.one (S.base y) (S.slotBox i y)
    (fun x _ => S.directBox x y) (cost y)
  have mon := Rat.mul_le_mul_of_nonneg_left S.one b0
  rw [Rat.mul_one] at mon
  exact raw.weaken (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left mon (Rat.pow_nonneg S.C0))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr S.v0))))

include S b0 cost in
theorem extra_room : ∀ i L target color x,Box (P.withInverseDensities.queryCoeff
    (fun y => P.withInverseDensities.clippedProbe (fixedQueryWindow Q r i (L++[target]))
      (rate t f i L target color) i L target y*P.withInverseDensities.probeScale color target y)
    i L x) (limit v C β) := by
  intro i L target color
  by_cases use : color=t
  · subst color
    rw [rate,ite_eq_left rfl]
    exact P.withInverseDensities.probe_clipped_room _ f i L target t C β _ S.one (S.limit0 b0)
      S.v0 S.base (S.slotBox i) (fun x _ => S.directBox x) (S.extraBox target) cost Rat.le_refl
  intro x
  have non := S.limit0 b0
  simp only [NativeAnchorPaint.queryCoeff,NativeAnchorPaint.clippedProbe,rate,ite_eq_right use,
    ite_self,Rat.zero_mul,Rat.mul_zero,Rat.div_def]
  exact ⟨by unfold limit at non ⊢;rw [Rat.div_def] at non;grind,non⟩

variable (z : Fin v)

noncomputable def standard :=
  P.withInverseDensities.queryMenu z (fixedQueryWindow Q r)
    (P.withInverseDensities.shortInk (fixedQueryWindow Q r) (fun _ _ => f))
    (limit v C β) (S.limit0 b0) (S.small Q r f b0 cost)

noncomputable def extraEdge :=
  P.withInverseDensities.probeMenu z Q r (rate t f)
    (limit v C β) (S.limit0 b0) (S.extra_room Q r f b0 cost)

noncomputable def both :=
  S.standard Q r f b0 cost z ++ S.extraEdge Q r f b0 cost z

theorem count (big : 2≤v) (guests : g≤2*v) (colors : c≤v) :
    (S.both Q r f b0 cost z).length≤v^9 := by
  rw [both,List.length_append]
  have one : (S.standard Q r f b0 cost z).length≤v^7 :=
    P.withInverseDensities.query_menu_count _ _ _ _ _ _ big guests
  have two : (S.extraEdge Q r f b0 cost z).length≤v^8 :=
    P.withInverseDensities.probe_menu_count _ _ _ _ _ _ _ big guests colors
  have step : v^7≤v^8 := Nat.pow_le_pow_right S.v0 (by decide)
  rw [show 9=8+1 by decide,Nat.pow_succ]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans one step) two)
    (by rw [←Nat.mul_two];exact Nat.mul_le_mul_left _ big)

def legal (Q : Name v g→Name v g→Prop) (r : Nat) (C β : Rat) (J : AtomTupleForecast v g c) : Prop :=
  J.free=1 ∧ J.range=limit v C β ∧ J.tags.length≤4 ∧
    ∀ X∈labelTuples v J.free,J.legal X=true→(J.tagsAt X).Pairwise (fun u w =>
      ¬PairWithin Q r (atomPair (literalPort u.1)) (atomPair (literalPort w.1)))

theorem shape (J) (m : J∈S.both Q r f b0 cost z) : legal Q r C β J := by
  rcases List.mem_append.mp m with bare|extra
  · have x := P.withInverseDensities.query_menu_arity _ _ _ _ _ _ bare
    have y := P.withInverseDensities.public_menu_separated Q r _ _ _ _ _ bare
    refine ⟨x.1,?_,x.2,y⟩
    obtain ⟨i,_,s⟩ := List.mem_flatMap.mp bare
    obtain ⟨L,_,rfl⟩ := List.mem_map.mp s
    rfl
  · have x := P.withInverseDensities.probe_menu_shape z Q r _ _ _ _ extra
    refine ⟨x.1,?_,x.2⟩
    obtain ⟨i,_,s⟩ := List.mem_flatMap.mp extra
    obtain ⟨L,_,a⟩ := List.mem_flatMap.mp s
    obtain ⟨target,_,c⟩ := List.mem_flatMap.mp a
    obtain ⟨color,_,rfl⟩ := List.mem_map.mp c
    rfl

end BulkSpokes
end BHPT.AtomPrep.PinMerge
