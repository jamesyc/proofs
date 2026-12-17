module
public import BHPT.AtomBulkFinishSpokes

@[expose] public section

/-! # Polynomial roster independent of the labels, the crop and the skeleton orientation

Only forms of arity at most three are offered. There is one
signed price per parent word, orientation law and prescription;
the same form may subsequently serve many occurrences. The
bound is uniform even when v depends on all other constants.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {p α C a β : Rat} {P : NativeAnchorPaint v g c} {t : Fin c}

namespace BulkWriter
variable (J : List (BulkWriter v p)) (K : Nat) (α : Rat)

noncomputable def profiles : List (Fin v→Rat) :=
  (List.range (K+1)).flatMap fun m =>
    ((bulkPatterns v m).filter (fun X => decide ((pins X).length≤3))).flatMap (table J K α)

theorem profile_priced (big : 1≤α) {f} (m : f∈profiles J K α) :
    ∀ y,Box (f y) (α^3) := by
  obtain ⟨d,_,l⟩ := List.mem_flatMap.mp m
  obtain ⟨X,b,a⟩ := List.mem_flatMap.mp l
  have h := of_decide_eq_true (List.mem_filter.mp b).2
  intro y
  apply (table_box J K α X f a y).weaken
  have q : ∀ n k : Nat,n≤k→α^n≤α^k := by
    intro n k e
    induction e with
    | refl => exact Rat.le_refl
    | @step k _ ih =>
      have m := Rat.mul_le_mul_of_nonneg_left big
        (Rat.pow_nonneg (n:=k) (Rat.le_trans (by decide : (0:Rat)≤1) big))
      rw [Rat.mul_one,←Rat.pow_succ] at m
      exact Rat.le_trans ih m
  exact q _ _ h

theorem profile_mem {T : AtomTemplate v g} {E : EdgeLaw v} (X : BulkPattern v)
    (R : RootedBulk T) (B : TrialBounds E p)
    (listed : (⟨E,B⟩ : BulkWriter v p)∈J) (rank : T.free≤K)
    (fixed : 0<T.fixed) (free : 0<T.free) (size : X.length=T.free)
    (few : (pins X).length≤3) (rate : (v:Rat)*p≤α) :
    unitPrice R B X∈profiles J K α :=
  List.mem_flatMap.mpr ⟨X.length,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨X,List.mem_filter.mpr
      ⟨bulk_patterns_complete _,decide_eq_true few⟩,
      table_mem J K α X R B listed rank fixed free size rate⟩⟩

theorem profile_count (big : 2≤v) (rank : K+1≤v) {d : Nat} (few : J.length≤v^d) :
    (profiles J K α).length≤v^(d+3*K+1) := by
  have pub : 0<v := by omega
  have grows : v+1≤v^2 := by
    rw [Nat.pow_two]
    have a := Nat.mul_le_mul_left v big
    omega
  refine Nat.le_trans (flatMap_length_bound _ _ (v^(d+3*K)) ?_) ?_
  · intro m l
    have lm := List.mem_range.mp l
    have count : ((bulkPatterns v m).filter (fun X => decide ((pins X).length≤3))).length ≤ v^(2*K) := by
      apply Nat.le_trans (List.length_filter_le _ _)
      rw [Nat.pow_mul]
      exact Nat.le_trans (bulk_patterns_count v m)
        (Nat.le_trans (Nat.pow_le_pow_left grows _) (Nat.pow_le_pow_right (Nat.pow_pos pub) (by omega)))
    refine Nat.le_trans (flatMap_length_bound _ _ (v^(d+K)) ?_) ?_
    · intro X mem
      have len := bulk_patterns_size (List.mem_filter.mp mem).1
      rw [Nat.pow_add]
      exact Nat.le_trans (table_count J K α X) (Nat.mul_le_mul few
        (Nat.le_trans (Nat.pow_le_pow_left rank _) (Nat.pow_le_pow_right pub (by omega))))
    exact Nat.le_trans (Nat.mul_le_mul_right _ count)
      (by rw [←Nat.pow_add,show 2*K+(d+K)=d+3*K by omega];exact Nat.le_refl _)
  rw [List.length_range,Nat.pow_succ,Nat.mul_comm (v^(d+3*K))]
  exact Nat.mul_le_mul_right _ rank
end BulkWriter

namespace BulkSpokes

variable (S : BulkSpokes P t C a)
    (Q : Name v g→Name v g→Prop) (r : Nat) (z : Fin v)
    (L : List (Fin v→Rat)) (b0 : 0≤β) (all : ∀ f∈L,∀ u,Box (f u) β)

noncomputable def menu : List (AtomTupleForecast v g c) :=
  L.attach.flatMap fun f => S.both Q r f.val b0 (all _ f.property) z

theorem sub {f} (m : f∈L) :
    S.both Q r f b0 (all _ m) z ⊆ S.menu Q r z L b0 all := by
  intro T l
  exact List.mem_flatMap.mpr ⟨⟨f,m⟩,List.mem_attach _ _,l⟩

theorem offered {J} (mem : J∈S.menu Q r z L b0 all) : legal Q r C β J := by
  obtain ⟨f,_,h⟩ := List.mem_flatMap.mp mem
  exact S.shape Q r f.val b0 (all _ f.property) z _ h

theorem width (big : 2≤v) (guests : g≤2*v) (colors : c≤v) {d : Nat}
    (few : L.length≤v^d) : (S.menu Q r z L b0 all).length≤v^(d+9) := by
  unfold menu
  rw [Nat.pow_add]
  exact Nat.le_trans (flatMap_length_bound _ _ (v^9) (fun f _ =>
      S.count Q r f.val b0 (all _ f.property) z big guests colors))
    (Nat.mul_le_mul_right _ (by rw [List.length_attach]; exact few))

theorem exact_charge {J} (mem : J∈S.menu Q r z L b0 all) :
    ((v^J.free:Nat):Rat)*J.range=C^5*(β*C) := by
  have a := S.offered Q r z L b0 all mem
  rw [a.1,a.2.1,Nat.pow_one,limit,Rat.mul_comm,Rat.div_mul_cancel]
  exact Rat.ne_of_gt (Rat.natCast_pos.mpr S.v0)

/-- What simultaneous raw sampling pays, without a range or
tuple count left to estimate for the caller. -/
def Seen (B : NativeBank v g) (n : Nat) (s : Rat)
    (P : NativeAnchorPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (δ : Rat) (J : AtomTupleForecast v g c) : Prop :=
  Box (scoreOf (J.colorRows P.stock st) σ-
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ

theorem budget {B : NativeBank v g} {n : Nat} {s δ e : Rat}
    {st : BulkStatus v g} {σ : BulkTape v g c} (e0 : 0≤e)
    (paid : ∀ J∈S.menu Q r z L b0 all,
      Seen B n s P st σ (3*δ+((v^J.free:Nat):Rat)*(J.range*((J.tags.length:Rat)*e))) J) :
    ∀ J∈S.menu Q r z L b0 all,Seen B n s P st σ (3*δ+C^5*(β*C)*(4*e)) J := by
  intro J mem
  have a := S.offered Q r z L b0 all mem
  have k : (J.tags.length:Rat)≤4 := Rat.natCast_le_natCast.mpr a.2.2.1
  have non := Rat.mul_nonneg (Rat.pow_nonneg (n:=5) S.C0) (Rat.mul_nonneg b0 S.C0)
  apply (paid J mem).weaken
  rw [←Rat.mul_assoc,S.exact_charge Q r z L b0 all mem]
  exact rat_add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right k e0) non)

end BulkSpokes
end BHPT.AtomPrep.PinMerge
