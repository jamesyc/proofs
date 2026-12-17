module
public import BHPT.SmallCoreOrdinaryCentered

@[expose] public section

/-! Explicit finite normal-row calibration at a large anchor.
This leaves only the separate protected exponential bill. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun

private theorem cutoff_drift_slack (p S : Nat) (β : Rat) (p0 : 0<p)
    (drift : β*(S:Rat)≤(p:Rat)/1000000000000) :
    0<(((p/25)/2+1:Nat):Rat)-β*(S:Rat) := by
  have pn : p<50*((p/25)/2+1) := by omega
  have real := Rat.natCast_lt_natCast.mpr pn
  rw [Rat.natCast_mul] at real
  have ppos := Rat.natCast_pos.mpr p0
  change (p:Rat)<(50:Rat)*(((p/25)/2+1:Nat):Rat) at real
  grind

/-- Ordinary row bad mass divided by the allowed number of bad rows
is ≤1/1000 at δ*=10⁻¹². No independence assumption or asymptotic
quantifier occurs here. -/
theorem large_anchor_ordinary_price (p r h S : Nat) (β : Rat) (p0 : 0<p) (hp : 0<h)
    (rp : r≤p) (β0 : 0≤β) (drift : β*(S:Rat)≤(p:Rat)/1000000000000) :
    ((r:Rat)*centeredPrice β h S (p/25))/((h/10+1:Nat):Rat)≤(1:Rat)/1000 := by
  let P := (p:Rat)
  let H := (h:Rat)
  let B := ((h/10+1:Nat):Rat)
  let t := (((p/25)/2+1:Nat):Rat)-β*(S:Rat)
  have pn : p<50*((p/25)/2+1) := by omega
  have kn := Rat.natCast_lt_natCast.mpr pn
  rw [Rat.natCast_mul] at kn
  change P<(50:Rat)*(((p/25)/2+1:Nat):Rat) at kn
  have Ppos : 0<P := Rat.natCast_pos.mpr p0
  have Hpos : 0<H := Rat.natCast_pos.mpr hp
  have Bpos : 0<B := Rat.natCast_pos.mpr (by omega)
  have tpos : 0<t := cutoff_drift_slack p S β p0 drift
  have sqpos : 0<t*t := Rat.mul_pos tpos tpos
  have lowerT : P/100≤t := by
    change β*(S:Rat)≤P/1000000000000 at drift
    dsimp only [t]
    grind
  have rH : h≤10*(h/10+1) := by omega
  have lowerH := Rat.natCast_le_natCast.mpr rH
  rw [Rat.natCast_mul] at lowerH
  change H≤(10:Rat)*B at lowerH
  have lowerB : H/10≤B := by grind
  have a : 0≤P/100 := by grind
  have b : 0≤H/10 := by grind
  have sq := RatBounds.square_mono a lowerT
  have p0' : 0≤P := Rat.le_of_lt Ppos
  have h0' : 0≤H := Rat.le_of_lt Hpos
  have numPos : 0≤4*β*H*(S:Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) β0) h0') Rat.natCast_nonneg
  have lhs := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr rp) numPos
  have drift'' : 4*β*H*(S:Rat)≤(4*H)*(P/1000000000000) := by
    change β*(S:Rat)≤P/1000000000000 at drift
    have d := Rat.mul_le_mul_of_nonneg_left drift (Rat.mul_nonneg (by decide : (0:Rat)≤4) h0')
    have eq : (4*H)*(β*(S:Rat))=4*β*H*(S:Rat) := by grind
    rw [eq] at d
    exact d
  have lhs2 := Rat.le_trans lhs (Rat.mul_le_mul_of_nonneg_left drift'' p0')
  have rhs := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lowerB
      (Rat.mul_nonneg a a)) (Rat.mul_le_mul_of_nonneg_left sq (Rat.le_of_lt Bpos))
  have rhs2 := Rat.mul_le_mul_of_nonneg_right rhs (by decide +kernel : (0:Rat)≤1/1000)
  have middle : P*((4*H)*(P/1000000000000))≤(H/10*(P/100*(P/100)))*(1/1000) := by
    have base : 0≤H*(P*P) := Rat.mul_nonneg h0' (Rat.mul_nonneg p0' p0')
    have q := Rat.mul_le_mul_of_nonneg_right
      (by decide +kernel : (4:Rat)/1000000000000≤1/100000000) base
    have left : P*((4*H)*(P/1000000000000))=(4/1000000000000:Rat)*(H*(P*P)) := by grind
    have right : (H/10*(P/100*(P/100)))*(1/1000)=(1/100000000:Rat)*(H*(P*P)) := by grind
    rw [left,right]
    exact q
  have pay := Rat.le_trans lhs2 (Rat.le_trans middle rhs2)
  have Bne := Rat.ne_of_gt Bpos
  have tne := Rat.ne_of_gt sqpos
  have canc : (B*(t*t))*(((r:Rat)*centeredPrice β h S (p/25))/B)=(r:Rat)*(4*β*H*(S:Rat)) := by
    calc
      _ = (B*B⁻¹)*((t*t)*(t*t)⁻¹)*((r:Rat)*(4*β*H*(S:Rat))) := by
        change (B*(t*t))*(((r:Rat)*((t*t)⁻¹*(4*β*H*(S:Rat))))/B)=_
        rw [Rat.div_def]
        grind
      _ = _ := by rw [Rat.mul_inv_cancel _ Bne,Rat.mul_inv_cancel _ tne,Rat.one_mul,Rat.one_mul]
  apply Rat.le_of_mul_le_mul_left (c := B*(t*t)) _ (Rat.mul_pos Bpos sqpos)
  change (B*(t*t))*(((r:Rat)*centeredPrice β h S (p/25))/B)≤_
  rw [canc]
  exact pay

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

/-- At a genuine large anchor, the ordinary second-moment price is
absorbed explicitly. The caller need supply only the protected
union price and physical local cap, not a separate ordinary tail. -/
theorem select_large_anchor_finish {H : Graph w} (p : Nat) (p0 : 0<p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (q : Rat) (one : 1≤q) (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (j U : Nat) (cap : (2*K)*j≤p/25)

    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (hpos : 0<(anchorSlots G S.slots anchor).length)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (drift : β*((forest.map (contactCount G (vertices S.slots))).sum:Rat)≤(p:Rat)/1000000000000)
    (reserve : (anchorSlots G S.slots anchor).length/10+U≤(anchorSlots G S.slots anchor).length)
    (guardPrice : priceRoster (anchorSlots G S.slots anchor) forest miss R floor q U≤(99:Rat)/100) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  let h := (anchorSlots G S.slots anchor).length
  let W := (forest.map (contactCount G (vertices S.slots))).sum
  have hn : h≤S.slots.length := (anchorSlots_induced G S.induced anchor).distinct.length_le_of_subset
    (fun _ he => (mem_anchorSlots.mp he).1)
  have room : 2*(p/25)+h/10<R.length := by
    have m := S.size
    omega
  refine S.select_mixed_prices R same rn matching available forest fn anchor miss run floor
    floorPos enough q one β β0 β1 j (p/25) (h/10) U h cap room reserve hit top
    (cutoff_drift_slack p W β p0 drift) ?_
  have price := large_anchor_ordinary_price p r h W β p0 hpos rp β0 drift
  change priceRoster (anchorSlots G S.slots anchor) forest miss R floor q U+
    ((R.length:Rat)*centeredPrice β h W (p/25))/((h/10+1:Nat):Rat)<1
  have eq : (R.length:Rat)=(r:Rat) := congrArg (fun x : Nat => (x:Rat)) same
  rw [eq]
  grind


theorem large_anchor_finish {H : Graph w} (p : Nat) (p0 : 0<p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (q : Rat) (one : 1≤q) (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (j U : Nat) (cap : (2*K)*j≤p/25)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (hpos : 0<(anchorSlots G S.slots anchor).length)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (drift : β*((forest.map (contactCount G (vertices S.slots))).sum:Rat)≤(p:Rat)/1000000000000)
    (reserve : (anchorSlots G S.slots anchor).length/10+U≤(anchorSlots G S.slots anchor).length)
    (guardPrice : priceRoster (anchorSlots G S.slots anchor) forest miss R floor q U≤(99:Rat)/100) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_large_anchor_finish p p0 rp large R same rn matching available
    forest fn anchor miss run floor floorPos enough q one β β0 β1 j U cap hit hpos top
    drift reserve guardPrice) real

end OrdinarySlots
end BHPT.SmallCore
