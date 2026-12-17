module
public import BHPT.PathCaseAPairCap

@[expose] public section

/-! The already combined corrected physical interior is a single
two-slot read at each fixed host pair. We post it before colors using
the original marks and trial laws, with no projected whole-event cap. -/
namespace BHPT.AtomPrep.PinMerge.PathInteriorProbe
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K r : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}
    {home : Fin g→Fin v→Prop} (Q : BulkGround home r)
    (P : BulkPaint v g c) (I : BulkInk c) (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)
    (y z : Fin v)

open scoped Classical in
noncomputable def weight (i : Fin g) :=
  if Q.common i [y,z] then S.pathPairInterior mark i y z/((v:Rat)^2) else 0

local notation "Ports" => (InteriorProbe.ports Q I y z)
variable (K₀ : Rat) (p0 : 0≤K₀)
    (fee : ∀ i,Box (weight Q S mark y z i*BulkGauge.gain P (InteriorProbe.ports Q I y z i)) K₀)

noncomputable def column : BulkColumn v g c where
  count := g
  arity := 2
  key := Sum.inr
  coverage := by
    intro L nd Y hit
    have p := injective_image_le L Y Sum.inr nd (fun _ _ h=>Sum.inr.inj h) hit
    omega
  wires i := BulkGauge.wires (Ports i)
  width i := by rw [BulkGauge.length]; exact InteriorProbe.ports_length Q I y z i
  reads := InteriorProbe.ports_seen Q I y z
  coeff i := weight Q S mark y z i*BulkGauge.gain P (Ports i)
  cap := K₀
  cap0 := p0
  small := fee

local notation "Col" => (column Q P I S mark y z K₀ p0 fee)

theorem far (r₀ : Nat) (rad : r₀≤r) : (Col).Far home r₀ :=
  InteriorProbe.ports_far Q I y z r₀ rad

theorem calibrated (M : Nat) (house : g≤2*v) (fits : (2*v:Nat)*K₀≤(M:Rat)) :
    (Col).Calibrated M := by
  refine ⟨show 0<2 from by decide,?_ ,?_⟩
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (show v≤2*v by omega)) p0) fits
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr house) p0) fits

theorem estimate {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ) :
    (Col).Estimate P=((List.finRange g).map (weight Q S mark y z)).sum := by
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (weight Q S mark y z i*BulkGauge.gain P (Ports i))*
    ((BulkGauge.wires (Ports i)).map (BulkWire.prediction P)).prod=_
  rw [Rat.mul_assoc,BulkGauge.exact_mean P _ (InteriorProbe.ports_valid Q P I y z supply pos i),Rat.mul_one]

theorem score (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) :
    scoreOf ((Col).late P d k ω) σ=
      ((List.finRange g).map fun i=>weight Q S mark y z i*
        BulkGauge.active P (Ports i) (BulkGauge.state P d k ω) σ).sum := by
  rw [BulkColumn.late,BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (weight Q S mark y z i*BulkGauge.gain P (Ports i))*
    productValue ((BulkGauge.wires (Ports i)).map (BulkWire.late P d k ω)) σ=_
  rw [Rat.mul_assoc,BulkGauge.exact_live]

theorem cost : (Col).cost P≤(g:Rat)*(2*K₀) := by
  unfold BulkColumn.cost
  have h := rat_sum_map_le (List.finRange g) _ (fun _=>2*K₀) (fun i _=>by
    let A := weight Q S mark y z i*BulkGauge.gain P (Ports i)
    change A.abs*(((BulkGauge.wires (Ports i)).length:Nat):Rat)*
      ((BulkGauge.wires (Ports i)).map (BulkWire.allow P)).prod≤_
    rw [BulkGauge.cost,BulkGauge.length,Rat.mul_one]
    have ab : A.abs≤K₀ := by
      have h := fee i
      unfold Box at h
      by_cases p : 0≤A
      · rw [Rat.abs_of_nonneg p]; exact h.2
      rw [Rat.abs_of_nonpos (by grind)]
      grind
    have a := Rat.mul_le_mul_of_nonneg_right ab (Rat.natCast_nonneg (a:=(Ports i).length))
    have b := Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (InteriorProbe.ports_length Q I y z i)) p0
    rw [Rat.mul_comm 2 K₀]
    exact Rat.le_trans a b)
  rw [rat_sum_const,List.length_finRange] at h
  exact h

theorem upper {ρ : Rat} (supply : InkSupply P I Q ρ) (pos : 0<ρ)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) (δ e : Rat) (e0 : 0≤e)
    (h : (Col).Read P d k ω σ δ e) :
    ((List.finRange g).map fun i=>weight Q S mark y z i*
      BulkGauge.active P (Ports i) (BulkGauge.state P d k ω) σ).sum≤
    ((List.finRange g).map fun i=>S.pathPairInterior mark i y z/((v:Rat)^2)).sum+
      (3*δ+(g:Rat)*(2*K₀)*e) := by
  have a := h.2
  rw [score Q P I S mark y z K₀ p0 fee d k ω σ,estimate Q P I S mark y z K₀ p0 fee supply pos] at a
  have b := rat_sum_map_le (List.finRange g) (weight Q S mark y z)
    (fun i=>S.pathPairInterior mark i y z/((v:Rat)^2)) (fun i _=>by
    unfold weight
    split
    · exact Rat.le_refl
    exact Rat.mul_nonneg (S.path_pair_interior_nonneg mark i y z)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))))))
  have c := Rat.mul_le_mul_of_nonneg_right (cost Q P I S mark y z K₀ p0 fee) e0
  grind

end BHPT.AtomPrep.PinMerge.PathInteriorProbe
