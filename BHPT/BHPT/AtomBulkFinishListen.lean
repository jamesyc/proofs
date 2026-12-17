module
public import BHPT.AtomBulkFinishDrift

@[expose] public section

/-! # Exact public charge of the joint denominator / role test family
The menu has no putative ordinary placement argument. The writer
table, paints and static incidence graph are fixed before the
protection and pin merge experiment. The elementary count and
range bounds below are those of the actual shared sampler.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}




open BulkSnapshot
namespace BulkSpokes

variable (S : BulkSpokes P t C a) (Q : Name v g→Name v g→Prop) (r : Nat) (z : Fin v)

include S in
theorem budget0 : 0≤C^5/(v:Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.pow_nonneg S.C0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr S.v0)))

include S in
theorem allowance : let W := fixedQueryWindow Q r
    ∀ i D y,Box ((aux P).queryCoeff ((aux P).unitInk W i D) i D y) (C^5/(v:Rat)) :=
  P.unit_room _ C a S.one S.positive S.cap S.v0 S.base S.slot S.direct

noncomputable def denominators : List (AtomTupleForecast v g c) :=
  let W := fixedQueryWindow Q r
  (aux P).queryMenu z W ((aux P).unitInk W) (C^5/(v:Rat)) S.budget0 (S.allowance Q r)

def Valid (Q : Name v g→Name v g→Prop) (r : Nat) (J : AtomTupleForecast v g c) : Prop :=
  J.free=1 ∧ J.tags.length≤4 ∧
    ∀ X∈labelTuples v J.free,J.legal X=true→(J.tagsAt X).Pairwise (fun u w =>
      ¬PairWithin Q r (atomPair (literalPort u.1)) (atomPair (literalPort w.1)))

theorem unit_shape {J : AtomTupleForecast v g c} (m : J∈S.denominators Q r z) :
    Valid Q r J ∧ ((v^J.free:Nat):Rat)*J.range=C^5 := by
  have u := (aux P).query_menu_arity _ _ _ _ _ _ m
  have clean := (aux P).public_menu_separated Q r _ _ _ _ _ m
  refine ⟨⟨u.1,u.2,clean⟩,?_⟩
  rw [u.1,Nat.pow_one]
  obtain ⟨i,_,s⟩ := List.mem_flatMap.mp m
  obtain ⟨D,_,rfl⟩ := List.mem_map.mp s
  change (v:Rat)*(C^5/(v:Rat))=C^5
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr S.v0))]

variable (J : List (BulkWriter v p)) (K : Nat) (big : 1≤α)

noncomputable def registers : List (AtomTupleForecast v g c) :=
  S.denominators Q r z ++ S.menu Q r z (BulkWriter.profiles J K α) (cube0 big)
    (fun _ m => BulkWriter.profile_priced J K α big m)

theorem registers_size (large : 2≤v) (guests : g≤2*v) (colors : c≤v) (rank : K+1≤v)
    {d : Nat} (few : J.length≤v^d) :
    (S.registers Q r z J K big).length≤v^(d+3*K+11) := by
  have u := (aux P).query_menu_count z (fixedQueryWindow Q r) ((aux P).unitInk (fixedQueryWindow Q r)) _ S.budget0
    (S.allowance Q r) large guests
  have f := BulkWriter.profile_count J K α large rank few
  have a := S.width Q r z _ (cube0 big)
    (fun _ m => BulkWriter.profile_priced J K α big m) large guests colors f
  rw [registers,List.length_append]
  let U := v^(d+3*K+1+9)
  have one : (S.denominators Q r z).length≤U :=
    Nat.le_trans u (Nat.pow_le_pow_right S.v0 (show 7≤d+3*K+1+9 by omega))
  have debit : U+U≤U*v := by rw [←Nat.mul_two]; exact Nat.mul_le_mul_left _ large
  exact Nat.le_trans (Nat.add_le_add one a) debit

theorem registers_price {J' : AtomTupleForecast v g c}
    (m : J'∈S.registers Q r z J K big) :
    Valid Q r J' ∧
    (((v^J'.free:Nat):Rat)*J'.range=C^5 ∨ ((v^J'.free:Nat):Rat)*J'.range=C^5*(α^3*C)) := by
  rcases List.mem_append.mp m with n|n
  · have a := S.unit_shape Q r z n
    exact ⟨a.1,.inl a.2⟩
  have a := S.offered Q r z _ _ _ n
  exact ⟨⟨a.1,a.2.2⟩,.inr (S.exact_charge Q r z _ _ _ n)⟩

theorem registers_cap {J' : AtomTupleForecast v g c} (m : J'∈S.registers Q r z J K big)
    {L : Rat} (cap : C^5*(α^3*C)≤L) : ((v^J'.free:Nat):Rat)*J'.range≤L := by
  rcases (S.registers_price Q r z J K big m).2 with n|n
  · have h : 1≤α^3 := by
      rw [show (3:Nat)=2+1 from rfl,Rat.pow_succ,Rat.pow_succ,Rat.pow_one]
      have prod (x y : Rat) (hx : 1≤x) (hy : 1≤y) : 1≤x*y := by
        have r := Rat.mul_le_mul_of_nonneg_left hy (Rat.le_trans (by decide) hx)
        rw [Rat.mul_one] at r
        exact Rat.le_trans hx r
      exact prod _ _ (prod _ _ big big) big
    have r : 1≤α^3*C := Rat.le_trans h (by
      have q := Rat.mul_le_mul_of_nonneg_left S.one (cube0 big)
      rwa [Rat.mul_one] at q)
    have q := Rat.mul_le_mul_of_nonneg_left r (Rat.pow_nonneg (n:=5) S.C0)
    rw [Rat.mul_one] at q
    rw [n]
    exact Rat.le_trans q cap
  rw [n]
  exact cap

end BulkSpokes
end BHPT.AtomPrep.PinMerge
