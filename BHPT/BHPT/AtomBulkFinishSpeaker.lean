module
public import BHPT.AtomBulkFinishScreens

@[expose] public section

/-! # The real varying-host score

The near-u mask may depend on the later crop.  We use the
unmasked, static price column in the catalogue and pay for
forbidden partners of the fixed names in the *actual* law.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}


namespace BulkGround
variable {home : Fin g→Fin v→Prop} {b : Nat}
    (G : BulkGround home b)

open scoped Classical in
noncomputable def seen (X : Trace v) (u : Fin v) : Bool := decide (G.clear X u)

theorem cheap (X : Trace v) (few : X.length≤3) {d : Nat}
    (cap : ∀ x,(G.banned (.inl x)).length≤d) :
    anchorReject (G.seen X)≤3*d := by
  have sub : (List.finRange v).filter (fun u => !G.seen X u)⊆
      X.flatMap (fun y => G.banned (.inl y)) := by
    classical
    intro u m
    apply Classical.byContradiction
    intro h
    have eq : G.seen X u=true := decide_eq_true ((G.reverse_clear _ _).mpr h)
    have miss := (List.mem_filter.mp m).2
    simp [eq] at miss
  exact Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) sub)
    (Nat.le_trans (flatMap_length_bound X _ d (fun y _ => cap y)) (Nat.mul_le_mul_right _ few))

open scoped Classical in
theorem clean_variable (X : Trace v) (target : Fin v) (m : target∈X) (u : Fin v)
    (live : G.seen X u=true) : u∉G.banned (.inl target) :=
  (G.reverse_clear _ _).mp (of_decide_eq_true live) ∘
    (fun h => List.mem_flatMap.mpr ⟨target,m,h⟩)

end BulkGround

namespace BulkSnapshot
variable {q β : Rat} (H : BulkSnapshot B P t s C a)

def frame (v : Nat) (C β η δ : Rat) (d l b : Nat) (q : Rat) :=
  bill v C β η δ d l + ((3*b:Nat):Rat)*(q*(β*C))

theorem trim (G : Fin v→Bool) (f : Fin v→Rat) (actual : Fin v→Rat)
    (slice : actual=anchorNum f G) (mass : Fin v→Rat) (bounds : ∀ u,0≤mass u ∧ mass u≤q)
    (bound : ∀ u,Box (f u) β) :
    Box (anchorSum (fun u => mass u*actual u)-anchorSum (fun u => mass u*f u))
      ((anchorReject G:Rat)*(q*β)) := by
  have x := (weighted_anchor_reject mass G f _ _ bounds bound).neg
  have h := anchor_numerator_split (fun u => mass u*f u) G
  have cut : (fun u => mass u*actual u)=anchorNum (fun u => mass u*f u) G := by
    funext u
    simp only [slice,anchorNum]
    split
    · rfl
    · exact Rat.mul_zero _
  rw [cut]
  exact (show (anchorSum (anchorNum (fun u => mass u*f u) G)-
      anchorSum (fun u => mass u*f u))= -anchorSum
        (anchorNum (fun u => mass u*f u) (fun u => !G u)) by grind) ▸ x

theorem static_size {i} {D : Trace v} {W : Fin v→Bool}
    {j k : Nat} (all : ∀ y,W y=true) (few : D.length≤3)
    (slot : anchorReject (P.staticSlot i)≤j)
    (edge : ∀ x,anchorReject (P.queryEdge x)≤k) :
    anchorReject (P.queryLegal W i D)≤j+3*k := by
  have a := P.static_reject_bound W i D j k slot (fun x _ => edge x)
  have wh : anchorReject W=0 := by
    rw [show W=(fun _ => true) from funext all]
    simp [anchorReject]
  rw [wh,Nat.zero_add] at a
  exact Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _)

theorem monotone {η δ β C : Rat} {d d' l l' : Nat} (d0 : d≤d') (h0 : l≤l')
    (b0 : 0≤β) (c0 : 0≤C) (v0 : 0<v) :
    bill v C β η δ d l≤bill v C β η δ d' l' := by
  have bc := Rat.mul_nonneg b0 c0
  have iv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  apply rat_add_le
  · apply rat_add_le Rat.le_refl
    exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr d0) (Rat.pow_nonneg c0)) (by decide)) bc) iv
  · apply rat_add_le Rat.le_refl
    exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr h0) (Rat.mul_nonneg c0 bc)) iv

variable {S : AtomTemplate v g} {home : Fin g→Fin v→Prop} {b : Nat}
    {I : BulkInk c} {ρ : Rat} {L : BulkLocal S B I home b p ρ} {G : BulkGround home b}
    (T : BulkDemand L G st σ)

theorem source_true (H : BulkSnapshot B P I.ordinaryEdge s C a)
    (active : ∀ x y,y∉G.banned (.inl x)→P.queryEdge x y=true)
    (i : Fin g) :
    T.source=anchorNum (fun u =>
      if T.position+1=S.free then
        unitPrice L.root L.trials T.shape u*(aux P).probe I.ordinaryEdge st σ i T.pivot u
      else unitPrice L.root L.trials T.shape u) (G.seen (pins T.shape)) := by
  classical
  funext u
  by_cases h : G.clear (pins T.shape) u
  · have keep : G.seen (pins T.shape) u=true := decide_eq_true h
    have ok := active _ _ (G.clean_variable _ _ T.hit u keep)
    rw [BulkDemand.source,ite_eq_left h,anchorNum,ite_eq_left keep,BulkDemand.fuel,H.paid i _ _ ok]
    split
    · exact Rat.mul_comm _ _
    · exact Rat.one_mul _
  have skip : G.seen (pins T.shape) u=false := decide_eq_false h
  rw [BulkDemand.source,ite_eq_right h,anchorNum,skip,ite_eq_right (by decide)]

theorem reference (profile : L.source.first=P.base) :
    T.target=anchorSum (fun y => P.base y*unitPrice L.root L.trials T.shape y)/(v:Rat) := by
  unfold BulkDemand.target unitAverage EdgeLaw.onHost anchorSum
  rw [profile,Rat.div_def,Rat.mul_comm,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  rw [Rat.div_def]
  grind

end BulkSnapshot
end BHPT.AtomPrep.PinMerge
