module
public import BHPT.AtomBulkFinishShoreTip
public import BHPT.AtomBulkFinishShorePress
public import BHPT.AtomPinSetSum

@[expose] public section

/-! # Signed color-dependent scores on the exact frozen fibre

The samples below are the actual surviving copies of one selected
source. In particular, the normalization is by the whole bank of
eligible copies, *not* by a preselected prefix of size pins.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary BulkPattern
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}

/-- An exposed history plus just the deterministic accounting facts
common to all signed queries. Query-specific receipts are separate. -/
structure BulkSelection (A : BulkHubOffer P H) where
  d : Nat
  k : BulkKeep v g
  ω : PlanAddress (bulkPlanSize P k)→Bool
  σ : BulkTape v g c
  p : Rat
  q : Rat
  ζ : Rat
  keep : P.keepRate=shoreKeep p q
  p0 : 0<p
  p1 : p≤1
  q0 : 0<q
  q1 : q≤1
  z : 0≤1+ζ
  scale : P.bank.scale=inflationPair p q ζ
  old : List (Edge v)
  sk : Fin g→List (Fin v)
  Z : List (Fin v)
  radius : Nat
  mask : A.mask=actualPinMask H old sk Z radius
  quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω
  upper : ∀ h∈H,(h.pins:Rat)⁻¹ *
    (P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω:Rat)≤1+2*ζ

namespace BulkSelection

/-- Recover the same physical and slot rate when using the original
one-rate construction. All signed and observed interfaces below
are shared by this specialization. -/
def uniform {A : BulkHubOffer P H}
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) (p ζ : Rat) (keep : P.keepRate=fun _ => p)
    (p0 : 0<p) (p1 : p≤1) (z : 0≤1+ζ) (scale : P.bank.scale=inflation p ζ)
    (old : List (Edge v)) (sk : Fin g→List (Fin v)) (Z : List (Fin v)) (radius : Nat)
    (mask : A.mask=actualPinMask H old sk Z radius)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (upper : ∀ h∈H,(h.pins:Rat)⁻¹ *
      (P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω:Rat)≤1+2*ζ) : BulkSelection A :=
  ⟨d,k,ω,σ,p,p,ζ,shore_uniform keep,p0,p1,p0,p1,z,scale,old,sk,Z,radius,mask,quota,upper⟩

variable {A : BulkHubOffer P H} (D : BulkSelection A) (h : {h // h∈H})

noncomputable def stock := A.frozen D.d D.k D.ω D.quota

noncomputable def mean (f : Fin v→Rat) : Rat :=
  let B := D.stock
  ((B.fibre h).bank.length:Rat)⁻¹*
    ((B.fibre h).bank.map (fun j => f ((B.copyName j).tip))).sum

theorem observed (f : Fin v→Rat) : D.mean h f=
    ((nativeHubSelectedCopies P.bank P.rounds D.d D.k D.ω h.val).length:Rat)⁻¹ *
    (anchorSum fun y => f y *
      indicator ((nativeHubSelectedCopies P.bank P.rounds D.d D.k D.ω h.val).any fun j =>
        decide ((P.bank.fiberName (rosterHome H) A.named P.rounds D.k j).tip=y))) := by
  unfold mean
  dsimp only
  rw [←D.stock.selected_tip_sum h f]
  rfl

variable (F : Rat) (F0 : 0≤F) (profile : ∀ y,Box (A.profile h.val.site y) F)
variable (δ e : Rat) (e0 : 0≤e)

def receipt (T : BulkTip P h.val) : Prop :=
  (T.column (A.active h.val h.property)).Read P D.d D.k D.ω D.σ δ e

noncomputable def tagValue (T : BulkTip P h.val) (y : Fin v) : Rat :=
  T.weight y * BulkGauge.active P (T.layer y) (BulkGauge.state P D.d D.k D.ω) D.σ

theorem bank_exact (T : BulkTip P h.val) :
    D.mean h (D.tagValue h T)=
      ((nativeHubSelectedCopies P.bank P.rounds D.d D.k D.ω h.val).length:Rat)⁻¹ *
      T.realized D.d D.k D.ω D.σ := by
  rw [D.observed h]
  apply congrArg (fun t : Rat => ((nativeHubSelectedCopies P.bank P.rounds D.d D.k D.ω h.val).length:Rat)⁻¹*t)
  unfold BulkTip.realized anchorSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [←BulkWinner.at_tip P D.d D.k D.ω (rosterHome H) A.named]
  unfold tagValue
  grind

def tagsLoss (T : BulkTip P h.val) : Rat :=
  (((3*δ+T.cap*(T.arity:Rat)*(P.bank.scale*A.upper)*e)+
    (v:Rat)*(((h.val.pins:Rat)⁻¹*T.cap)*(1/((2^P.rounds:Nat):Rat)))+D.ζ*(T.cap*F))+
    (guardTargets H D.old D.sk D.Z D.radius h.val).length*(T.cap*(v:Rat)⁻¹*F))

include F0 profile e0 in
theorem bank_mean (T : BulkTip P h.val) (rd : D.receipt h δ e T) :
    Box (D.mean h (D.tagValue h T)-T.aim A) (D.tagsLoss h F δ e T) := by
  rw [D.bank_exact]
  exact T.normalize_shore A h.property F F0 profile D.d D.k D.ω D.σ D.p D.q D.ζ D.keep D.p0 D.p1 D.q0 D.q1
    D.z D.scale D.old D.sk D.Z D.radius D.mask δ e e0 rd
    ⟨D.quota _ h.property,D.upper _ h.property⟩

variable (L : BulkLink P) (first : Bool)

noncomputable def paid (f : Fin v→Rat) (y : Fin v) : Rat :=
  L.cut f y * L.multiplier (BulkGauge.state P D.d D.k D.ω) D.σ first y

def loss (C : Rat) : Rat :=
  L.toll A h.val C F D.ζ e δ (guardTargets H D.old D.sk D.Z D.radius h.val).length

include F0 profile e0 in
theorem link_mean (f : Fin v→Rat) (C : Rat) (c0 : 0≤C) (limit : ∀ y,Box (f y) C)
    (rd : D.receipt h δ e (L.test h.val first f C c0 limit)) :
    Box (D.mean h (D.paid L first f)-BulkLink.reference A h.val f)
      (D.loss h F δ e L C) := by
  rw [D.observed h]
  exact L.normalized_shore A h.val first f C c0 limit F F0 profile h.property
    D.d D.k D.ω D.σ D.p D.q D.ζ D.keep D.p0 D.p1 D.q0 D.q1 D.z D.scale D.old D.sk D.Z D.radius D.mask
    δ e e0 rd ⟨D.quota _ h.property,D.upper _ h.property⟩

variable {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    (R : RootedBulk S) (B : TrialBounds E p) (eq : A.profile h.val.site=E.first)
    (α : Rat) (α0 : 0≤α) (rate : (v:Rat)*p≤α)

def roleTest (X : BulkPattern v) (pos : 0<S.free) (size : X.length=S.free)
    (α0 : 0≤α) (rate : (v:Rat)*p≤α) : BulkTip P h.val :=
  L.test h.val first (unitPrice R B X) (α^(pins X).length)
    (Rat.pow_nonneg α0) (unit_price_bound R B pos X size α rate)

include F0 profile e0 eq in
theorem single_mean (x : Fin S.free) (y : Fin v)
    (rd : D.receipt h δ e (roleTest h L first R B α (single S.free x.val y)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) (single_size _ _ _ x.isLt).1 α0 rate)) :
    Box (D.mean h (D.paid L first (unitPrice R B (single S.free x.val y))) -
      (E.orient (R.polarity B x.val)).first y) (D.loss h F δ e L α) := by
  rw [←role_mean R B A h.val eq x y]
  have a := D.link_mean h F F0 profile δ e e0 L first _ _ _ _ rd
  change Box (_ - _) (D.loss h F δ e L (α^(pins (single S.free x.val y)).length)) at a
  rw [(single_size _ _ y x.isLt).2,List.length_singleton,Rat.pow_one] at a
  exact a

include F0 profile e0 eq in
theorem joint_mean (t : LocalEdge S) (m : t∈S.graph.edges) (inside : t.high.val<S.free) :
    ∃ b,∀ y z,D.receipt h δ e (roleTest h L first R B α
      (double S.free t.low.val t.high.val y z) (by omega)
      (double_size S.free t.low.val t.high.val y z t.property inside).1 α0 rate) →
      Box (D.mean h (D.paid L first (unitPrice R B (double S.free t.low.val t.high.val y z))) -
        (E.orient b).joint (z,y)) (D.loss h F δ e L (α^2)) := by
  obtain ⟨b,u⟩ := inner_mean R B A h.val eq t m inside
  refine ⟨b,fun y z rd => ?_⟩
  rw [←u y z]
  have a := D.link_mean h F F0 profile δ e e0 L first _ _ _ _ rd
  change Box (_ - _) (D.loss h F δ e L
    (α^(pins (double S.free t.low.val t.high.val y z)).length)) at a
  rw [(double_size S.free t.low.val t.high.val y z t.property inside).2] at a
  exact a

end BulkSelection
end BHPT.AtomPrep.PinMerge
