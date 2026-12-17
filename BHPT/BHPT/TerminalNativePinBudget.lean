module
public import BHPT.TerminalNativePinColumns
public import BHPT.AtomBulkFinishExposure

@[expose] public section

/-! # Pin toll at a fixed structural budget

The pre-atom inflation and the signed delivery cap do not depend on K.
Only the vanishing finite-size errors may use the eventual atom size.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor TerminalMoments Decomp
namespace PinToll

def fillFactor (F : Rat) : Rat := 2*((1+F)+2*(1+F)*F)+3*F

theorem repair_exact (v a : Nat) (F : Rat) :
    PinFill.cost v a F=((a:Rat)*fillFactor F)*(v:Rat)⁻¹ := by
  unfold PinFill.cost PinFill.base fillFactor
  simp only [Rat.div_def]
  grind

def spatialCoeff (α ρ F : Rat) : Rat :=
  (1+F)+α^3*ρ⁻¹*F+α^3*F+fillFactor F*α^3

def precision (α ρ β bill : Rat) : Rat :=
  bill/(4*(3+α^3*ρ⁻¹*2*β+α^3*ρ⁻¹))

def tollCutoff (C j : Nat) (α ρ F bill : Rat) :=
  bulkGuardCutoff C j (spatialCoeff α ρ F) bill

theorem precision_pos {α ρ β bill : Rat}
    (α0 : 0≤α) (ρ0 : 0<ρ) (β0 : 0≤β) (bill0 : 0<bill) :
    0<precision α ρ β bill := by
  have c := Rat.mul_nonneg (Rat.pow_nonneg (n:=3) α0) (Rat.le_of_lt (Rat.inv_pos.mpr ρ0))
  have b := Rat.mul_nonneg (Rat.mul_nonneg c (by decide : (0:Rat)≤2)) β0
  have d : 0<4*(3+α^3*ρ⁻¹*2*β+α^3*ρ⁻¹) := Rat.mul_pos (by decide) (by grind)
  exact Rat.mul_pos bill0 (Rat.inv_pos.mpr d)

/-- Pay all seven coefficients with one finite source envelope and the
actual normalized dyadic round. The only non-vanishing term is inflation. -/
theorem total_within_cutoff (C j v n Q G W a : Nat)
    {α ρ F β ζ e δ bill : Rat} (v0 : 0<v) (α0 : 0≤α) (ρ0 : 0<ρ) (F0 : 0≤F)
    (β0 : 0≤β) (bill0 : 0<bill) (bill1 : bill≤1)
    (poly : G+W+a≤2^(C*(v.log2.log2+1)^j))
    (large : tollCutoff C j α ρ F bill≤v)
    (δsmall : δ≤precision α ρ β bill) (esmall : e≤precision α ρ β bill)
    (round : (Q:Rat)/((2^n:Nat):Rat)≤precision α ρ β bill)
    (inflate : ζ*(α^3*ρ⁻¹*F)≤bill/4) :
    PinFill.base v a F≤1/4 ∧
    PinToll.total v n Q G W α ρ F β ζ e δ (PinFill.cost v a F)≤bill := by
  let l := α^3
  let c := l*ρ⁻¹
  let m := spatialCoeff α ρ F
  let τ := precision α ρ β bill
  have vR := Rat.natCast_pos.mpr v0
  have vi := Rat.le_of_lt (Rat.inv_pos.mpr vR)
  have l0 : 0≤l := Rat.pow_nonneg α0
  have c0 : 0≤c := Rat.mul_nonneg l0 (Rat.le_of_lt (Rat.inv_pos.mpr ρ0))
  have k0 : 0≤fillFactor F := by
    unfold fillFactor
    have a := Rat.mul_nonneg (show 0≤2*(1+F) by grind) F0
    grind
  have lo : 0≤1+F := by grind
  have f1 := Rat.mul_nonneg c0 F0
  have f2 := Rat.mul_nonneg l0 F0
  have f3 := Rat.mul_nonneg k0 l0
  have m0 : 0≤m := Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg lo f1) f2) f3
  have paid := bulk_guard_from_cutoff C j m bill m0 bill0 v large _ poly
  have space : ((G+W+a:Nat):Rat)*m*(v:Rat)⁻¹≤bill/4 := by
    have h : 1≤1+bill := by grind
    have x := Rat.mul_le_mul_of_nonneg_left h
      (Rat.mul_nonneg Rat.natCast_nonneg m0 : 0≤((G+W+a:Nat):Rat)*m)
    rw [Rat.mul_one] at x
    have y := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans x paid) vi
    rw [Rat.mul_assoc (bill/4),Rat.mul_inv_cancel _ (Rat.ne_of_gt vR),Rat.mul_one] at y
    exact y
  have column : PinFill.base v a F≤bill/4 := by
    have mF : 1+F≤m := by dsimp [m,spatialCoeff,c,l] at *; grind
    have width : a≤G+W+a := by omega
    have a := Rat.mul_le_mul_of_nonneg_right
      (PinToll.product (Rat.natCast_le_natCast.mpr width) mF lo Rat.natCast_nonneg) vi
    exact Rat.le_trans a space
  refine ⟨Rat.le_trans column (Rat.mul_le_mul_of_nonneg_right bill1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))),?_⟩
  have scG : c*F≤m := by dsimp [m,spatialCoeff,c,l] at *; grind
  have scW : l*F≤m := by dsimp [m,spatialCoeff,c,l] at *; grind
  have scA : fillFactor F*l≤m := by dsimp [m,spatialCoeff,c,l] at *; grind
  have g := Rat.mul_le_mul_of_nonneg_left scG (Rat.natCast_nonneg (a:=G))
  have w := Rat.mul_le_mul_of_nonneg_left scW (Rat.natCast_nonneg (a:=W))
  have a' := Rat.mul_le_mul_of_nonneg_left scA (Rat.natCast_nonneg (a:=a))
  have all := Rat.mul_le_mul_of_nonneg_right (rat_add_le (rat_add_le g w) a') vi
  rw [←Rat.add_mul,←Rat.add_mul,←Rat.natCast_add,←Rat.natCast_add] at all
  have spatial := Rat.le_trans all space
  let d := 3+c*2*β+c
  have ce : 0≤c*2*β := Rat.mul_nonneg (Rat.mul_nonneg c0 (by decide)) β0
  have d0 : 0<d := by dsimp [d]; grind
  have p := rat_add_le (rat_add_le (Rat.mul_le_mul_of_nonneg_left δsmall (by decide : (0:Rat)≤3))
    (Rat.mul_le_mul_of_nonneg_left esmall ce)) (Rat.mul_le_mul_of_nonneg_left round c0)
  rw [←Rat.add_mul,←Rat.add_mul] at p
  have τeq : d*τ=bill/4 := by
    have eq := Rat.div_mul_cancel (a:=bill) (Rat.ne_of_gt (Rat.mul_pos (by decide : (0:Rat)<4) d0))
    change τ*(4*d)=bill at eq
    have et := Rat.mul_le_mul_of_nonneg_right (show τ*(4*d)≤bill by rw [eq]; exact Rat.le_refl) (by decide +kernel : 0≤(4:Rat)⁻¹)
    have eb : bill/4=d*τ := by
      have ee := Rat.mul_inv_cancel (4:Rat) (by decide)
      simp only [Rat.div_def]
      grind
    exact eb.symm
  change _≤d*τ at p
  rw [τeq] at p
  unfold PinToll.total
  rw [repair_exact]
  simp only [Rat.div_def,Rat.one_mul] at p spatial inflate ⊢
  dsimp [c,l] at *
  grind

end PinToll
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

def slotBankCap (κ ρ : Rat) : Rat := κ*ρ/40

/-- Separate the fixed signed-source precision from finite-size
row/fence precision. Otherwise an inflation chosen before K would
have to satisfy a tolerance that already depends on K. -/
theorem BulkBoard.census_debit_independent_bank (B : BulkBoard R v c) {L : Fin g→Nat}
    (cost : D.Costed w v L) {κ err : Rat} (κ0 : 0<κ)
    (tariff : slotStructuralTariff B.amp B.floor B.μ (κ/2)≤w)
    (δsmall : B.δ≤slotTolerance K B.amp B.floor B.μ (κ/2))
    (esmall : B.error≤slotTolerance K B.amp B.floor B.μ (κ/2))
    (fenceSmall : B.ε≤slotTolerance K B.amp B.floor B.μ (κ/2))
    (bankSmall : err≤slotBankCap κ B.floor)
    (i : Fin g) (y : Fin v) :
    B.debit (B.census i y _ B.plain_coeffs) err≤κ/20*(v:Rat) := by
  let T := B.census i y _ B.plain_coeffs
  have κ2 := Rat.mul_pos κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have a0 : 0≤B.amp := Rat.le_trans (by decide) B.window.constant
  have t0 := slotTolerance_pos K a0 B.bank.positive B.window.min κ2
  have base := B.census_debit_paid cost κ2 tariff δsmall esmall fenceSmall (Rat.le_of_lt t0) i y
  have f0 : T.fee 0=0 := by unfold BulkReport.fee; rw [Rat.mul_zero,Rat.mul_zero]
  have dif : B.debit T err=B.debit T 0+T.fee err := by
    unfold BulkBoard.debit BulkReport.costFor
    rw [f0,Rat.add_zero]
  have x := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left bankSmall (Rat.natCast_nonneg (a:=v))) T.pos
  change T.fee err≤B.floor⁻¹*((v:Rat)*slotBankCap κ B.floor) at x
  have e : B.floor⁻¹*((v:Rat)*slotBankCap κ B.floor)=κ/40*(v:Rat) := by
    unfold slotBankCap
    have h := Rat.inv_mul_cancel B.floor (Rat.ne_of_gt B.bank.positive)
    simp only [Rat.div_def]
    grind
  rw [e] at x
  rw [dif]
  have z := rat_add_le base x
  rwa [←Rat.add_mul,show κ*(2:Rat)⁻¹/20+κ/40=κ/20 by grind] at z

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble FamilyAnchorState PinSample
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r : Nat) (D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : D.Sound} {A P : NativeAnchorState D v O E} {W : List (Fin g)}
    (run : NativeAnchorRun good p A W) {hist : Trace v} (reached : run.Reaches P hist)
    (empty : ∀ i,(A.cur.A i).1=0)
    (gfar : P.cur.GuestFar) (home : P.cur.S.fixedHubs=X.hub)
    (rad : r≤P.cur.S.radius)

/-- The entire paid-pin term of the live slot report. The draw that
clears incoming degrees provides the centered read, and its earlier
color selection provides the bias. The bank sees their signed sum. -/
theorem settled_pin_score_paid {L L' : Fin g→Nat} (cost : D.Costed w v L)
    (M : BulkSelection offer) (δ e ε μ : Rat)
    (win : BulkWindow (publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
      (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ)
    (profile : offer.profile=J.book.pin.O)
    (Y : List (BulkColumn v g 5))
    (rows : ∀ q∈Y++nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer,
      q.Read (T.colors.bulkPaint t scale protect) M.d M.k M.ω M.σ δ e)
    {Y₀ : List (Fin v)} {r₀ k : Nat} (mask : offer.mask=X.actualPinPool Y₀ r₀)
    {z C₀ bill : Rat} (ready : U.Ready L' w v k z C₀) (bill0 : 0<bill) (bill1 : bill≤1)
    (V : BulkSeed.Tests R v) {q : List (List (M.namedStock mask).Copy)}
    (paid : Joint (M.namedStock mask).stock q)
    (passed : (nativePinSeed T t scale protect r (BulkGauge.state _ M.d M.k M.ω) M.σ).Passed
      X (M.namedStock mask) V v z C₀ paid)
    (sound : ∀ i,(U i).Sound) (fees : C.jointFloor⁻¹*α≤C₀)
    {Q D₁ s c₀ j : Nat} (low : ∀ h : X.HostHub,v≤Q*h.val.pins)
    (degree : ∀ h∈X.hub,(oldNeighbors M.old h.site).length≤D₁)
    (skel : ∀ i,(M.sk i).length≤s) (z0 : 0≤M.ζ)
    (poly : M.guardCap D₀ D₁ s+3*((D₀+1)^r+(b+2*(D₀+1)^r))+J.a ≤2^(c₀*(v.log2.log2+1)^j))
    (large : PinToll.tollCutoff c₀ j α C.jointFloor J.M bill≤v)
    (δsmall : δ≤PinToll.precision α C.jointFloor (B.scale*offer.upper) bill)
    (esmall : e≤PinToll.precision α C.jointFloor (B.scale*offer.upper) bill)
    (round : (Q:Rat)/((2^t:Nat):Rat)≤PinToll.precision α C.jointFloor (B.scale*offer.upper) bill)
    (inflate : M.ζ*(α^3*C.jointFloor⁻¹*J.M)≤bill/4)
    (i : Fin g) (y : Fin v) (plain : (fun _ _=>1)∈V y) :
    let H := provisionalPressureBoard T t scale protect r run reached empty gfar home rad
      cost D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ δ e ε μ win
    let Q := H.census i y _ H.plain_coeffs
    Q.factor≠0 → Box (X.paidScore ((M.namedStock mask).allocation paid) (Q.scaledRow v)) (z+6*bill) := by
  intro H Q₀ live
  have face : 0≤J.M := Rat.le_trans (by decide) J.m1
  have beta := Rat.mul_nonneg B.scale_nonneg offer.upper0
  obtain ⟨repair,limit⟩ := PinToll.total_within_cutoff c₀ j v t Q (M.guardCap D₀ D₁ s)
    (3*((D₀+1)^r+(b+2*(D₀+1)^r))) J.a J.v0 (Rat.le_trans (by decide) α1)
    C.joint_floor.1 face beta bill0 bill1 poly large δsmall esmall round inflate
  have bias := settled_pin_forecast T t scale protect r D₀ b α α1 rate cap thin offer
    run reached empty gfar home rad cost M δ e ε μ win profile Y rows mask ready
    (Rat.le_of_lt bill0) repair low degree skel z0 limit i y live
  have center := settled_pin_slot_read T t scale protect r run reached empty gfar home rad
    cost sound J.same D₀ b α α1 rate cap thin (BulkGauge.state _ M.d M.k M.ω) M.σ
    δ e ε μ win (M.namedStock mask) ready V paid passed fees i y plain
  unfold BulkBoard.pinDeviation at center
  have c := center.add bias
  rwa [Rat.sub_add_cancel] at c

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge Decomp
variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)

private theorem skeleton_edge_room {e : Edge v} (m : e∈X.skeletonEdges) :
    ∃ i,e.low∈X.occupied i ∧ e.high∈X.occupied i := by
  unfold skeletonEdges skeletonBook at m
  rw [List.map_map] at m
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp m
  have src := X.skeleton_source_mem.mp o.property
  refine ⟨o.val.1,?_⟩
  have a : X.label o.val.1 o.val.2.low∈X.occupied o.val.1 :=
    List.mem_map_of_mem src.2.1
  have b : X.label o.val.1 o.val.2.high∈X.occupied o.val.1 :=
    List.mem_map_of_mem src.2.2
  dsimp only [Function.comp_def,Prod.snd]
  unfold skeletonInstall Edge.ofDistinct
  split
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

private theorem neighbor_pair (x y : Fin v) (e : Edge v)
    (h : (if x=e.low then some e.high else if x=e.high then some e.low else none)=some y) :
    (e.low=x ∧ e.high=y) ∨ (e.low=y ∧ e.high=x) := by
  split at h
  · rename_i h1
    exact .inl ⟨h1.symm,Option.some.inj h⟩
  split at h
  · rename_i h1
    exact .inr ⟨Option.some.inj h,h1.symm⟩
  · contradiction

/-- The old-physical degree used in the pin normalization is bounded
by the same concrete scaffold palette width, with no host-order charge. -/
theorem old_neighbor_width (x : Fin v) :
    (oldNeighbors X.skeletonEdges x).length≤
      (X.columnCap+1)*(X.bound.fixedDegree+X.bound.perGuest) := by
  have nd : (oldNeighbors X.skeletonEdges x).Nodup := by
    unfold oldNeighbors
    apply X.skeleton_edges_nd.filterMap
    intro e f neq y he z hf same
    subst z
    apply neq
    have a := neighbor_pair x y e he
    have b := neighbor_pair x y f hf
    have el := e.property
    have fl := f.property
    change e.low.val<e.high.val at el
    change f.low.val<f.high.val at fl
    rcases a with ⟨l₁,r₁⟩|⟨l₁,r₁⟩ <;> rcases b with ⟨l₂,r₂⟩|⟨l₂,r₂⟩
    all_goals first
      | exact Subtype.ext (Prod.ext (l₁.trans l₂.symm) (r₁.trans r₂.symm))
      | rw [l₁,r₁] at el; rw [l₂,r₂] at fl; omega
  apply Nat.le_trans (nd.length_le_of_subset (l₂:=X.scaffoldPalette.forbidden (.inl x)) ?_)
    (X.scaffold_palette_row _)
  intro y my
  obtain ⟨e,me,read⟩ := List.mem_filterMap.mp my
  obtain ⟨i,lo,hi⟩ := X.skeleton_edge_room me
  have seen : x∈X.occupied i ∧ y∈X.occupied i := by
    rcases neighbor_pair x y e read with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨a ▸ lo,b ▸ hi⟩
    · exact ⟨b ▸ hi,a ▸ lo⟩
  change y∈(X.occupiedBy x).flatMap X.occupied
  exact List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true seen.1⟩,seen.2⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge Coins Nibble
variable {v g K c : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)

/-- The entire spatial numerator is subpolynomial at the actual
source dimensions: old neighbours, old guest roster, the two genuine
colour-board balls, and the book's exceptional-site repair. -/
theorem pin_toll_source_exponent {P : BulkPaint v g c} {offer : BulkHubOffer P X.hub}
    (M : BulkSelection offer) (a r z : Nat) (z0 : 0<z)
    (hD : X.bound.fixedDegree+1≤2^z) (hS : X.bound.perGuest+1≤2^z)
    (hC : X.bound.cap+1≤2^z) (hm : M.radius≤z) (hr : r≤z)
    (ha : a≤admissionLimit X.bound.fixedDegree) (hZ : M.Z.length≤a) :
    let D := X.bound.fixedDegree
    let s := D+X.bound.perGuest
    let b := (X.columnCap+1)*s
    M.guardCap D b s + 3*((D+1)^r+(b+2*(D+1)^r)) + a≤2^(11*z^2) := by
  intro D s b
  let B := (2:Nat)^z
  have B0 : 0<B := Nat.pow_pos (by decide)
  have B2 : 2≤B := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<(2:Nat)) z0
  have s2 : s≤2*B := by dsimp [s,D,B] at *; omega
  have cols : X.columnCap+1≤2*B := by unfold columnCap; dsimp [B] at *; omega
  have b4 : b≤B^4 := by
    have h := Nat.mul_le_mul cols s2
    have one : (2*B)^2≤(B*B)^2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right B B2) 2
    rw [show (2*B)*(2*B)=(2*B)^2 by rw [Nat.pow_two]] at h
    have t : (B*B)^2=B^4 := by rw [←Nat.pow_two B,←Nat.pow_mul]
    exact Nat.le_trans h (t ▸ one)
  have d : D≤B := by dsimp [D,B]; omega
  have a5 : a≤B^5 := by
    have d3 : D*D*D≤B^3 := by
      rw [Nat.pow_succ B 2,Nat.pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul d d) d
    have bb : B≤B^3 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right B0 (by decide : 1≤3)
    have e : D+D*(2*D*D)≤3*B^3 := by
      rw [show D*(2*D*D)=2*(D*D*D) by ac_rfl]
      have x := Nat.mul_le_mul_left 2 d3
      have y := Nat.le_trans d bb
      omega
    have x : 3≤B^2 := Nat.le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_left B2 2)
    have q := Nat.mul_le_mul_right (B^3) x
    rw [←Nat.pow_add] at q
    exact Nat.le_trans ha (Nat.le_trans e q)
  have ball {r₀ : Nat} (h : r₀≤z) : (D+1)^r₀≤B^z :=
    Nat.le_trans (Nat.pow_le_pow_left hD _) (Nat.pow_le_pow_right B0 h)
  let m := B^(z+5)
  have e1 : 1≤m := Nat.one_le_pow _ _ (by omega)
  have e2 : s≤m := by
    have h := Nat.le_trans s2 (Nat.mul_le_mul_right B B2)
    rw [←Nat.pow_two] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right B0 (by omega))
  have e3 : b≤m := Nat.le_trans b4 (Nat.pow_le_pow_right B0 (by omega))
  have e4 : (D+1)^r≤m := Nat.le_trans (ball hr) (Nat.pow_le_pow_right B0 (by omega))
  have e5 : (D+1)^M.radius≤m := Nat.le_trans (ball hm) (Nat.pow_le_pow_right B0 (by omega))
  have e6 : a≤m := Nat.le_trans a5 (Nat.pow_le_pow_right B0 (by omega))
  unfold BulkSelection.guardCap
  have pay : s+b+(D+1)^M.radius+M.Z.length+1 +
      3*((D+1)^r+(b+2*(D+1)^r)) + a≤18*m := by omega
  have B5 : 18≤B^5 := Nat.le_trans (by decide : 18≤2^5) (Nat.pow_le_pow_left B2 5)
  have q := Nat.mul_le_mul_right m B5
  change 18*m≤B^5*B^(z+5) at q
  rw [←Nat.pow_add] at q
  have join := Nat.le_trans pay q
  change _≤(2^z)^(5+(z+5)) at join
  rw [←Nat.pow_mul] at join
  apply Nat.le_trans join
  apply Nat.pow_le_pow_right (by decide)
  have t := Nat.mul_le_mul_left z (show 5+(z+5)≤11*z by omega)
  simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using t

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Decomp

/-- One merge precision meets both the ordinary row error and the
literal pin invoice, without redefining native bank inflation. -/
def pinTollMergePrecision (K : Nat) (α ρ μ κ β ζ bill : Rat) : Rat :=
  min (slotMergePrecision K α ρ μ (κ/2) ζ) (PinToll.precision α ρ β bill)

theorem actual_pin_toll_merge (w K v : Nat) {α ρ μ κ β ζ bill : Rat}
    (a0 : 0≤α) (p0 : 0<ρ) (m0 : 0<μ) (k0 : 0<κ) (b0 : 0≤β) (z0 : 0<ζ) (bill0 : 0<bill)
    (large : terminalMergeCutoff w K (pinTollMergePrecision K α ρ μ κ β ζ bill)≤v) :
    ∃ Z : PocketMerge,
      let h := mergeLogDepth v
      let a := terminalMergeMultiplier w K
      let Q := 2*Decomp.hubQuota w K v
      let q := pinTollMergePrecision K α ρ μ κ β ζ bill
      let δ := q/8
      0<δ ∧ δ≤ζ/8 ∧ Z.loss≤ζ/8 ∧
      Z.steps≤a*h^5 ∧ Z.reach+1≤a*h^5 ∧ Q+1≤2^(a*h^5) ∧
      (Q:Rat)≤ζ/4*((2^Z.steps:Nat):Rat) ∧
      δ≤slotTolerance K α ρ μ (κ/2) ∧ Z.loss≤slotTolerance K α ρ μ (κ/2) ∧
      δ≤PinToll.precision α ρ β bill ∧ Z.loss≤PinToll.precision α ρ β bill ∧
      (Q:Rat)/((2^Z.steps:Nat):Rat)≤PinToll.precision α ρ β bill := by
  let q := pinTollMergePrecision K α ρ μ κ β ζ bill
  let τ := slotTolerance K α ρ μ (κ/2)
  let τ' := PinToll.precision α ρ β bill
  have κ2 := Rat.mul_pos k0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have zz := slotTolerance_pos K a0 p0 m0 κ2
  have pp := PinToll.precision_pos a0 p0 b0 bill0
  have pre : 0<min ζ τ ∧ min ζ τ≤ζ ∧ min ζ τ≤τ := by
    rw [Rat.min_def]; split <;> grind
  have all : 0<q ∧ q≤ζ ∧ q≤τ ∧ q≤τ' := by
    change 0<min (min ζ τ) τ' ∧ min (min ζ τ) τ'≤ζ ∧ min (min ζ τ) τ'≤τ ∧
      min (min ζ τ) τ'≤τ'
    rw [Rat.min_def (n:=min ζ τ) (m:=τ')]
    split <;> grind
  obtain ⟨Z,δ0,loss,steps,reach,piles,quota⟩ := terminal_merge_schedule w K q all.1 v large
  have z : q/8≤ζ/8 := Rat.mul_le_mul_of_nonneg_right all.2.1
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<8)))
  have qτ : q/8≤τ := by simp only [Rat.div_def] at *; grind
  have qτ' : q/8≤τ' := by simp only [Rat.div_def] at *; grind
  have den : 0<((2^Z.steps:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have rr : (2*Decomp.hubQuota w K v:Nat)/((2^Z.steps:Nat):Rat)≤q/4 := by
    have u := Rat.mul_le_mul_of_nonneg_right quota (Rat.le_of_lt (Rat.inv_pos.mpr den))
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt den),Rat.mul_one] at u
    exact u
  have qr : q/4≤τ' := by simp only [Rat.div_def] at *; grind
  have nativeQ : ((2*Decomp.hubQuota w K v:Nat):Rat)≤ζ/4*((2^Z.steps:Nat):Rat) := by
    refine Rat.le_trans quota (Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt den))
    exact Rat.mul_le_mul_of_nonneg_right all.2.1 (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4)))
  exact ⟨Z,δ0,z,Rat.le_trans loss z,steps,reach,piles,nativeQ,qτ,Rat.le_trans loss qτ,qτ',
    Rat.le_trans loss qτ',Rat.le_trans rr qr⟩

end BHPT.AtomPrep.PinMerge
