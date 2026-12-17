module
public import BHPT.AtomBulkFinishGauge

@[expose] public section

/-! # Signed averages in the fibre of a fixed source

At each candidate host, the pin wire comes from the protected bank,
whereas the optional extra addresses are literal color queries on
the same post-merge tape. Their conditional forecasts are *not*
multiplied after looking at any selected copies.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat} {P : BulkPaint v g c} {h : HubPlacement v g}

structure BulkTip (P : BulkPaint v g c) (h : HubPlacement v g) where
  layer : Fin v→List (BulkColor v g c)
  tag : Fin c
  arity : Nat
  length : ∀ y,(layer y).length + 1≤arity
  reads : ∀ y,BulkGauge.seen (layer y) (.inl y)
  valid : ∀ y,BulkGauge.valid P (layer y)
  weight : Fin v→Rat
  cap : Rat
  cap0 : 0≤cap
  base : ∀ y,Box (weight y) cap
  fee : ∀ y,Box (weight y*BulkGauge.gain P (layer y)) cap

namespace BulkTip
variable (T : BulkTip P h) (pos : 0<h.pins)

def column : BulkColumn v g c where
  count := v
  key := Sum.inl
  arity := T.arity
  coverage := by
    intro L u Y f
    have q := injective_image_le L Y Sum.inl u (fun _ _ eq => Sum.inl.inj eq) f
    by_cases n : 0<T.arity
    · exact Nat.le_trans q (Nat.le_mul_of_pos_left _ n)
    · have e : L=[] := List.eq_nil_iff_forall_not_mem.mpr (fun i _ =>
        n (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (T.length i)))
      rw [e]
      exact Nat.zero_le _
  wires := fun y => BulkWinner.wire h y T.tag::BulkGauge.wires (T.layer y)
  width := by
    intro y
    rw [List.length_cons,BulkGauge.length]
    exact T.length y
  reads := by
    intro y a m
    rcases List.mem_cons.mp m with e|b
    · rw [e,BulkWinner.pair]
      exact .inr rfl
    · exact T.reads y a b
  coeff := fun y => (h.pins:Rat)⁻¹*(T.weight y * BulkGauge.gain P (T.layer y))
  cap := (h.pins:Rat)⁻¹*T.cap
  cap0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))) T.cap0
  small := by
    intro y
    have q := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))
    have b : Box (h.pins:Rat)⁻¹ (h.pins:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
    exact b.mul (T.fee y)

theorem calibrated (v0 : 0<v) (Q M : Nat) (floor : v≤Q*h.pins) (charge : (Q:Rat)*T.cap≤(M:Rat)) :
    (T.column pos).Calibrated M := by
  have ub := Rat.natCast_le_natCast.mpr floor
  rw [Rat.natCast_mul] at ub
  have q := Rat.natCast_pos.mpr pos
  have p := Rat.mul_le_mul_of_nonneg_right ub (Rat.le_of_lt (Rat.inv_pos.mpr q))
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt q),Rat.mul_one] at p
  have b := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right p T.cap0) charge
  rw [Rat.mul_assoc] at b
  exact ⟨Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (T.length ⟨0,v0⟩),b,b⟩

def Apart (home : Fin g→Fin v→Prop) (r : Nat) : Prop :=
  ∀ y,BulkGauge.clean (T.layer y) home r ∧
    ∀ a∈BulkGauge.wires (T.layer y),BulkWire.Separated home r (BulkWinner.wire h y T.tag) a

theorem far {home : Fin g→Fin v→Prop} {r : Nat} (a : T.Apart home r) :
    (T.column pos).Far home r :=
  fun y => List.pairwise_cons.mpr ⟨(a y).2,(a y).1⟩

variable (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c)

noncomputable def realized : Rat :=
  anchorSum fun y => T.weight y*BulkWinner.occupied P d k ω h y*
    BulkGauge.active P (T.layer y) (BulkGauge.state P d k ω) σ

theorem live : scoreOf ((T.column pos).late P d k ω) σ=
    (h.pins:Rat)⁻¹*T.realized d k ω σ := by
  unfold BulkColumn.late realized anchorSum
  rw [BulkColumn.score,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  let L := BulkGauge.wires (T.layer y)
  let u := BulkWire.late P d k ω
  let node := BulkWinner.wire h y T.tag
  have cons : productValue ((node::L).map u) σ=(u node).eval σ*productValue (L.map u) σ := by
    simp only [productValue,List.map_cons,List.prod_cons]
  change (h.pins:Rat)⁻¹*(T.weight y * BulkGauge.gain P (T.layer y))*
    productValue ((node::L).map u) σ=_
  rw [cons]
  have eq : (u node).eval σ=BulkWinner.occupied P d k ω h y :=
    BulkWinner.observed _ _ _ _ _ _ _ _
  rw [eq,←BulkGauge.exact_live]
  unfold L u
  grind

theorem forecast : (T.column pos).Estimate P=
    anchorSum (fun y => ((h.pins:Rat)⁻¹*T.weight y)*
      BulkWire.prediction P (BulkWinner.wire h y T.tag)) := by
  unfold BulkColumn.Estimate anchorSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  let a := BulkWire.prediction P (BulkWinner.wire h y T.tag)
  let b := ((BulkGauge.wires (T.layer y)).map (BulkWire.prediction P)).prod
  have m : BulkGauge.gain P (T.layer y)*b=1 :=
    BulkGauge.exact_mean P (T.layer y) (T.valid y)
  change (h.pins:Rat)⁻¹*(T.weight y * BulkGauge.gain P (T.layer y))*(a*b)=
    ((h.pins:Rat)⁻¹*T.weight y)*a
  rw [show (h.pins:Rat)⁻¹*(T.weight y * BulkGauge.gain P (T.layer y))*(a*b)=
    ((h.pins:Rat)⁻¹*T.weight y)*a*(BulkGauge.gain P (T.layer y)*b) by grind,m,Rat.mul_one]

variable {H : List (HubPlacement v g)} (A : BulkHubOffer P H) (m : h∈H)

/- Total bias does not grow as the minimum source size shrinks. -/
include m in
theorem cost : (T.column pos).cost P≤T.cap*(T.arity:Rat)*(P.bank.scale*A.upper) := by
  let f := fun _ : Fin v => T.cap*(T.arity:Rat)*A.price
  have ub : (T.column pos).cost P≤anchorSum f := by
    unfold BulkColumn.cost anchorSum
    apply rat_sum_map_le
    intro y _
    have M := A.one h m y T.tag
    let a := (T.column pos).coeff y
    let b := ((T.column pos).wires y).length
    let r := BulkWire.allow P (BulkWinner.wire h y T.tag)
    have a0 : 0≤(h.pins:Rat)⁻¹*T.cap := (T.column pos).cap0
    have aa : a.abs≤(h.pins:Rat)⁻¹*T.cap := box_abs_le ((T.column pos).small y)
    have bb : b≤T.arity := (T.column pos).width y
    have q₁ := Rat.mul_le_mul_of_nonneg_right aa (Rat.natCast_nonneg (a := b))
    have q₂ := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr bb) a0
    have q₃ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans q₁ q₂)
      (BulkWire.allow_nonneg P (BulkWinner.wire h y T.tag))
    have q₄ := Rat.mul_le_mul_of_nonneg_left M (Rat.mul_nonneg T.cap0
      (Rat.natCast_nonneg (a := T.arity)))
    change a.abs * (b:Rat) *
      (((BulkWinner.wire h y T.tag::BulkGauge.wires (T.layer y)).map (BulkWire.allow P)).prod)≤_
    rw [List.map_cons,List.prod_cons,BulkGauge.cost,Rat.mul_one]
    apply Rat.le_trans q₃
    change (h.pins:Rat)⁻¹*T.cap*(T.arity:Rat)*r≤_
    rw [show (h.pins:Rat)⁻¹*T.cap*(T.arity:Rat)*r=
      T.cap*(T.arity:Rat)*((h.pins:Rat)⁻¹*r) by grind]
    exact q₄
  unfold anchorSum f at ub
  rw [rat_sum_const,List.length_finRange] at ub
  apply Rat.le_trans ub
  unfold BulkHubOffer.price
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr A.order))
  rw [Rat.div_def,show (v:Rat)*(T.cap*(T.arity:Rat)*(P.bank.scale*A.upper*(v:Rat)⁻¹))=
    (v:Rat)*(v:Rat)⁻¹*(T.cap*(T.arity:Rat)*(P.bank.scale*A.upper)) by grind,inv,Rat.one_mul]
  exact Rat.le_refl

def expected : Rat :=
  anchorSum (fun y => T.weight y * targetCredit A.mask (rosterBase A.profile) h y)

include m in
theorem expected_error (p ζ : Rat) (keep : P.keepRate=fun _ => p)
    (p0 : 0<p) (p1 : p≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ) :
    Box ((T.column pos).Estimate P-(1+ζ)*((h.pins:Rat)⁻¹*(T.expected A)))
      ((v:Rat)*(((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))) := by
  rw [T.forecast]
  unfold expected anchorSum
  rw [←rat_sum_map_scale,←rat_sum_map_scale,←rat_sum_map_sub]
  have q := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos))
  have b : Box (h.pins:Rat)⁻¹ (h.pins:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  let L := ((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat))
  have row (y : Fin v) (_ : y∈List.finRange v) :
      Box ((h.pins:Rat)⁻¹*T.weight y*BulkWire.prediction P (BulkWinner.wire h y T.tag)-
        (1+ζ)*((h.pins:Rat)⁻¹*(T.weight y*targetCredit A.mask (rosterBase A.profile) h y))) L := by
    have hit := (b.mul (T.base y)).mul (A.expected h m y T.tag p ζ keep p0 p1 z scale)
    rw [show (h.pins:Rat)⁻¹*T.weight y*BulkWire.prediction P (BulkWinner.wire h y T.tag)-
        (1+ζ)*((h.pins:Rat)⁻¹*(T.weight y*targetCredit A.mask (rosterBase A.profile) h y))=
        (h.pins:Rat)⁻¹*T.weight y*(BulkWire.prediction P (BulkWinner.wire h y T.tag)-
          (1+ζ)*targetCredit A.mask (rosterBase A.profile) h y) by grind]
    exact hit
  have r := sum_box _ _ _ row
  rw [rat_sum_const,List.length_finRange] at r
  exact r

include m in
theorem sample (p ζ : Rat) (keep : P.keepRate=fun _ => p)
    (p0 : 0<p) (p1 : p≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ)
    (δ e : Rat) (e0 : 0≤e) (receipt : (T.column pos).Read P d k ω σ δ e) :
    Box ((h.pins:Rat)⁻¹*T.realized d k ω σ-(1+ζ)*((h.pins:Rat)⁻¹*T.expected A))
      ((3*δ+T.cap*(T.arity:Rat)*(P.bank.scale*A.upper)*e)+
        (v:Rat)*(((h.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))) := by
  have q := T.expected_error pos A m p ζ keep p0 p1 z scale
  have s := Rat.mul_le_mul_of_nonneg_right (T.cost pos A m) e0
  unfold BulkColumn.Read at receipt
  rw [T.live] at receipt
  have r := (receipt.weaken (rat_add_le (Rat.le_refl (a := 3*δ)) s)).add q
  rw [show (h.pins:Rat)⁻¹*T.realized d k ω σ-(T.column pos).Estimate P+
      ((T.column pos).Estimate P-(1+ζ)*((h.pins:Rat)⁻¹*T.expected A))=
      (h.pins:Rat)⁻¹*T.realized d k ω σ-(1+ζ)*((h.pins:Rat)⁻¹*T.expected A) by grind] at r
  exact r

end BulkTip
end BHPT.AtomPrep.PinMerge
