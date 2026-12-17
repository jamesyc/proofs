module
public import BHPT.PhysicalReserveCutoff

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v w K r D b a m L H j χ c Q : Nat} {τ : Rat}
local notation "guest" => skeletonPerGuest v w K
local notation "shadow" => ((D+1)^r+(b+2*(D+1)^r))
local notation "all" => fullGuard v w K D b a m r
local notation "V" => (v:Rat)

variable {p z f u x d : Nat}
open Scaffold.Price TerminalMoments
local notation "edge" => m*guest+1

/-- Native slot and edge masks, plus the only product used in the
predecessor charge. -/
theorem residual_footprints (pos : 0<v)
    (wide : ∀ i : Nat,i≤all^2→(i:Rat)/V≤τ)
    (mask : z≤guest+m*guest+(D+1)^r+a+1)
    (gate : x≤guest+m+3) (rare : f≤a*D) (slots : u≤(D+1)^r+m) :
    (z:Rat)/V≤τ ∧ ((edge:Nat):Rat)/V≤τ ∧ ((x*(edge):Nat):Rat)/V≤τ ∧ (f:Rat)≤τ*V ∧
      (u:Rat)≤τ*V ∧ ((m*guest:Nat):Rat)≤τ*V ∧ ((a*D:Nat):Rat)≤τ*V := by
  have parts := guard_parts_big (v:=v) (w:=w) (K:=K) (D:=D) (b:=b) (a:=a) (m:=m) (r:=r)
  have size : all≤all^2 := by rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ parts.1
  exact ⟨wide z (by omega),wide (edge) (by omega),wide (x*(edge)) (by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)),
    guard_mass pos wide (by omega),guard_mass pos wide (by omega),
    guard_mass pos wide (by omega),guard_mass pos wide (by omega)⟩

theorem host_from_width (τ0 : 0<τ) (cover : 2≤τ*(L:Rat))
    (tall : 0<L) (well : L≤w) : 0<w ∧ 1/(w:Rat)≤τ := by
  have w0 := Nat.lt_of_lt_of_le tall well
  have p := Rat.natCast_pos.mpr w0
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr well) (Rat.le_of_lt τ0)
  refine ⟨w0, Rat.le_of_mul_le_mul_right ?_ p⟩
  rw [Rat.div_mul_cancel (Rat.ne_of_gt p)]
  exact Rat.le_trans (by decide : (1:Rat)≤2) (Rat.le_trans cover h)

variable {β A chart α F depth e δ η uPin : Rat} {C : SColorScale}
  {t amp g : Nat}
local notation "ρ" => C.jointFloor
local notation "tick" => pressureTick chart α ρ F C.ε c
local notation "gain" => primaryGain τ
local notation "bits" => primaryBits τ
local notation "load" => thinLoad v L
local notation "pack" => captureCost v shadow bits m
local notation "price" => sourceFee v g w f u F chart δ e
    (V*(2*(V/((gain):Rat)))+hubBudget v C.ζ F depth δ e)
    (Scaffold.predecessorToll v x (edge) chart δ e
      (Scaffold.linkBill v Q z (edge) depth F C.ζ (1/((2^t:Nat):Rat)) ρ δ e) τ)
    (activeFee v d w c (stopBudget v r D load m (wideCost v (longMenu v L) bits) pack)
      chart (tick*rowSlope chart) τ)
local notation "Z" => PrimaryScale v w K Q D r (primaryDepth c*gain+1) gain
  (primaryDepth c) (longMenu v L) bits L c t chart depth C.ζ τ

set_option maxHeartbeats 1500000 in
theorem bought_reserve (v0 : 0<v) (few : g≤2*v)
    (b0 : 0<β) (ap : 0<A) (stock : A≤C.stock) (c0 : 0≤chart) (a1 : 1≤α)
    (hi : ρ≤1) (f0 : 0≤F) (depth0 : 0≤depth) (div : depth≤(c:Rat))
    (pre : C.ε≤spend β (3/5+2*A⁻¹)) (τ0 : 0<τ)
    (post : τ≤paymentTick β A chart α ρ F c)
    (ds : δ≤τ) (es : e≤τ) (zs : C.ζ≤τ) (eta : η≤τ) (pin : uPin≤τ)
    (width : primaryWidth τ c amp≤L) (big : L≤v) (rich : (8+3*loadMultiple c)*L≤w)
    (q : Q≤guest) (fine : ((48*(D+1)*Q:Nat):Rat)≤C.ζ*((2^t:Nat):Rat))
    (P : GuardScale v w K D b a m r (H*(v.log2.log2+1)^j))
    (cut : primaryReserveCutoff K c H j L chart β τ≤v)
    (mask : z≤guest+m*guest+(D+1)^r+a+1)
    (gate : x≤guest+m+3) (rare : f≤a*D) (slots : u≤(D+1)^r+m)
    (rail : (d:Rat)/V≤tick) (host : 1/(w:Rat)≤tick) :
    Z ∧ Screen v shadow bits ∧ 4*shadow*Q≤blockSize v bits ∧ 4*2^bits*shadow*c≤v ∧
    0<gain ∧ 3*gain*amp*((D+1)^r+m)≤v ∧
    BulkBoard.residualFee g v w a D (m*guest) load pack gain α δ e η price uPin C≤(reserve β v:Rat) ∧
      (reserve β v:Rat)≤β*V := by
  obtain ⟨s0,sg,dens,hc,l0,sz,width',_,_⟩ := primary_parameters τ0 width
  obtain ⟨Z₀,test,paid,billed,tight,room,wide⟩ := primary_ready v0 τ0 width big rich div q fine P cut
  have lr : L≤w := Nat.le_trans (Nat.le_mul_of_pos_left L (by omega)) rich
  obtain ⟨w0,cheap⟩ := host_from_width τ0 sz l0 lr
  have h := (screen_billed dens test.room (capture_tall l0 big width')).2.2.2
  obtain ⟨capture,_,stop⟩ := stop_mass v0 l0 big sz hc wide Z₀.scr h test tight
  obtain ⟨mg,ed,wg,ex,port,old,comp⟩ := residual_footprints v0 wide mask gate rare slots
  have debt := primary_active_mass v0 w0 c0 a1 C.joint_floor.1 hi f0 C.ε0 rail host stop
  have direct := primary_spine_mass v0 c0 C.joint_floor.1 f0 depth0 ds es zs
    (primary_dyad zs fine) mg ed wg
  have sum := primary_total_mass v0 w0 c0 f0 depth0 ds es zs sg port few cheap ex direct debt
  refine ⟨Z₀,test,paid,billed,s0,room,?_⟩
  exact residual_ready b0 (Nat.le_trans (Nat.le_max_left _ _) cut) ap stock c0 div pre (Rat.le_of_lt τ0)
    post v0 few (Rat.le_trans (by decide) a1) ds es eta pin old (thin_mass l0 big sz)
    cheap comp sg capture sum

end BHPT.AtomPrep.Decomp.Stage
