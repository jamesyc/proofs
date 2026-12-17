module
public import BHPT.OldGateNative

@[expose] public section

/-! A single fixed-target pin test for the actual new-anchor direct
colour. Its forbidden set is *exactly* the static edge mask, rather
than the possibly larger forbidden list used for an ordinary edge. -/
namespace BHPT.AtomPrep.PinMerge.BulkSnapshot
open Coins Nibble PinColor Binary
variable {g v c : Nat} {H : List (HubPlacement v g)}
    {B : BulkPaint v g c} {P : NativeAnchorPaint v g c} {t : Fin c}
    {a C s : Rat} (J : BulkSnapshot B P t s C a)

def directBan (P : NativeAnchorPaint v g c) (z : Fin v) :=
  (List.finRange v).filter (fun y => !P.queryEdge z y)

theorem direct_ban (P : NativeAnchorPaint v g c) (z y : Fin v) :
    y∉directBan P z ↔ P.queryEdge z y=true := by
  simp [directBan,List.mem_finRange]

def gateLink (cap : a≤1) (z : Fin v) : BulkLink B where
  target := z
  ink := P.directColor
  ban := directBan P z
  loop := by
    simp [directBan,List.mem_finRange,NativeAnchorPaint.queryEdge]
  floor := a
  floor0 := J.rate.positive
  floor1 := cap
  supply y h m := by
    have on := (direct_ban P z y).mp h
    rw [NativeAnchorPaint.queryEdge,dite_eq_left m] at on
    rw [J.density]
    exact J.rate.direct _ on

theorem oneReceipt : ∀ y : Fin v,Box ((fun _ => (1:Rat)) y) 1 :=
  fun _=>⟨show -(1:Rat)≤1 by decide,Rat.le_refl⟩

variable (cap : a≤1) (z : Fin v)
    {A : BulkHubOffer B H} (M : BulkSelection A) (h : {h // h∈H})

def directTest := (J.gateLink cap z).test h.val true (fun _=>1) 1 (by decide) oneReceipt

theorem direct_tag (y : Fin v) :
    M.paid (J.gateLink cap z) true (fun _=>1) y =
      ((aux P).tags (BulkGauge.state B M.d M.k M.ω) M.σ).direct y z := by
  rw [(aux P).direct_symmetric _ _ y z]
  by_cases on : P.queryEdge z y=true
  · by_cases ne : z≠y
    · have u := on
      rw [NativeAnchorPaint.queryEdge,dite_eq_left ne] at u
      have live : y∉(J.gateLink cap z).ban := (direct_ban P z y).mpr on
      rw [BulkSelection.paid,BulkLink.cut,ite_eq_left live,Rat.one_mul,BulkLink.multiplier,ite_eq_left rfl]
      change edgeFactor B _ _ P.directColor z y=_
      rw [edgeFactor_of_ne _ _ _ _ _ _ ne,rawFactor,J.density,BulkSlice.BulkPaintRead,J.stocks]
      simp only [NativeAnchorPaint.tags,dite_eq_left ne]
      rw [ite_eq_left (show (aux P).staticEdge (Edge.ofDistinct z y ne)=true from u),Rat.div_def,Rat.mul_comm]; rfl
    simp [NativeAnchorPaint.queryEdge,ne] at on
  have inactive : ¬y∉(J.gateLink cap z).ban := fun m => on ((direct_ban P z y).mp m)
  rw [BulkSelection.paid,BulkLink.cut,ite_eq_right inactive,Rat.zero_mul]
  by_cases ne : z≠y
  · rw [NativeAnchorPaint.queryEdge,dite_eq_left ne] at on
    simp only [NativeAnchorPaint.tags,dite_eq_left ne]
    rw [ite_eq_right (show ¬(aux P).staticEdge (Edge.ofDistinct z y ne)=true from on)]
  simp [NativeAnchorPaint.tags,ne]

variable {δ e F : Rat}
def tested (δ e : Rat) := M.receipt h δ e (J.directTest cap z h)
def fee (F δ e : Rat) := M.loss h F δ e (J.gateLink cap z) 1

theorem direct_average (F0 : 0≤F) (profile : ∀ y,Box (A.profile h.val.site y) F)
    (norm : anchorSum (A.profile h.val.site)=(v:Rat)) (e0 : 0≤e)
    (read : J.tested cap z M h δ e) :
    Box (M.mean h (fun y=>((aux P).tags (BulkGauge.state B M.d M.k M.ω) M.σ).direct y z)-1)
      (J.fee cap z M h F δ e) := by
  have m := M.link_mean h F F0 profile δ e e0 (J.gateLink cap z) true
    (fun _=>1) 1 (by decide) oneReceipt read
  have t : BulkLink.reference A h.val (fun _=>1)=1 := by
    unfold BulkLink.reference anchorSum
    simp only [Rat.mul_one,Rat.div_def]
    rw [show (fun y=>A.profile h.val.site y*(v:Rat)⁻¹)=
      (fun y=>(v:Rat)⁻¹*A.profile h.val.site y) from funext (fun _=>Rat.mul_comm _ _),
      rat_sum_map_scale]
    exact (congrArg ((v:Rat)⁻¹ * ·) norm).trans
      (Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr A.order)))
  rw [t,show M.paid (J.gateLink cap z) true (fun _=>1)=_ from funext (J.direct_tag cap z M)] at m
  exact m

end BHPT.AtomPrep.PinMerge.BulkSnapshot
