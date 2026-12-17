module
public import BHPT.PhysicalResidualMass

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open SmallMenu FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
open TerminalMoments PinMerge.BulkBoard
variable {v g w a D old load gain cap : Nat} {C : SColorScale}
  {τ α ρ ε δ e η fee pinFee p : Rat}
local notation "V" => (v:Rat)
local notation "joint" => C.jointFloor
local notation "stock" => C.stock

variable {β A x y chart F : Rat}

/- The residual allowance β is fixed before the color error ε;
only the later tolerance depends on the joint color floor. -/
def spend (β p : Rat) : Rat := (β/8)/(max p 1)
def reserve (β : Rat) (v : Nat) : Nat := natCeil (β/2*(v:Rat))

theorem spend_spec (b0 : 0<β) (p : Rat) :
    0<spend β p ∧ ∀ z,0≤z→z≤spend β p→∀ q,q≤p→z*q≤β/8 := by
  have pos : 0<max p 1 ∧ p≤max p 1 := by rw [Rat.max_def]; split <;> grind only
  have t := Rat.mul_pos b0 (Rat.inv_pos.mpr (by decide : (0:Rat)<8))
  refine ⟨Rat.mul_pos t (Rat.inv_pos.mpr pos.1),?_⟩
  intro z z0 k q qp
  have u := Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt pos.1)
  rw [spend,Rat.div_mul_cancel (Rat.ne_of_gt pos.1)] at u
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans qp pos.2) z0) u

theorem large_charge {q : Rat} {k : Nat} (z0 : 0<β) (q0 : 0<q)
    (width : natCeil (q/β)≤k) : q≤β*(k:Rat) := by
  have t := Rat.mul_pos q0 (Rat.inv_pos.mpr z0)
  have l := Rat.le_trans (natCeil_between (q/β) (Rat.le_of_lt t)).1 (Rat.natCast_le_natCast.mpr width)
  have h := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt z0)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt z0),Rat.mul_comm] at h

theorem reserve_price {p q : Rat} (b0 : 0<β) (vbig : natCeil (8/β)≤v)
    (pa : p≤β/8) (pb : q≤β/8) :
    V*(p+q)+1≤(reserve β v:Rat) ∧ (reserve β v:Rat)≤β*V := by
  have wide := large_charge b0 (by decide : (0:Rat)<8) vbig
  have up := Rat.mul_le_mul_of_nonneg_left (rat_add_le pa pb) (Rat.natCast_nonneg (a:=v))
  have base := natCeil_between (β/2*V) (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt b0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2)))) Rat.natCast_nonneg)
  unfold reserve
  grind only

def paymentTick (β A chart α ρ F y : Rat) :=
  spend β (residualSlope A α ρ (sourceSlope chart ρ F y))

theorem residual_ready (b0 : 0<β) (vbig : natCeil (8/β)≤v)
    (ap : 0<A) (stockWide : A≤stock) (cp : 0≤chart) (depth : x≤y)
    (pre : C.ε≤spend β (3/5+2*A⁻¹)) (τ0 : 0≤τ)
    (post : τ≤paymentTick β A chart α joint F y)
    (v0 : 0<v) (few : g≤2*v) (a0 : 0≤α)
    (ds : δ≤τ) (es : e≤τ) (eta : η≤τ) (pin : pinFee≤τ)
    (ow : (old:Rat)≤τ*V) (sw : (load:Rat)≤τ*V) (host : 1/(w:Rat)≤τ)
    (gu : ((a*D:Nat):Rat)≤τ*V) (ag : 1/(gain:Rat)≤τ)
    (used : (cap:Rat)≤τ*V*V) (sum : fee≤V*(C.ε/2+τ*sourceSlope chart joint F x)) :
    residualFee g v w a D old load cap gain α δ e η fee pinFee C
      ≤ (reserve β v:Rat) ∧ (reserve β v:Rat)≤β*V := by
  obtain ⟨d,f⟩ := residual_mono (α:=α) (ρ:=joint) ap stockWide
    (source_mono (F:=F) C.joint_floor.1 cp depth)
  have e₀ := (spend_spec b0 _).2 C.ε (Rat.le_of_lt C.ε0) pre _ d
  rw [Rat.mul_comm C.ε] at e₀
  have e₁ := (spend_spec b0 _).2 τ τ0 post _ f
  have room := reserve_price b0 vbig e₀ e₁
  exact ⟨Rat.le_trans (residual_mass v0 few a0 ds es eta pin ow sw host gu ag used sum)
    room.1,room.2⟩

end BHPT.AtomPrep.Decomp.Stage
