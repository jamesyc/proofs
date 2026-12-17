module
public import BHPT.PathCaseAPreRawMenu
public import BHPT.SolWeightedPinLoad

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition
open FamilyAnchorState.NativeAnchorRun (loadBits loadMultiple degree_load_bits)
variable {v g K w l : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) (X : S.D.Scaffold v)

noncomputable def pathLinkRates : ChargeRow W.family := fun i x=>w*(S.D i).linkDegree x

theorem path_link_off : S.D.offHubs S.pathLinkRates := by
  intro i a m
  unfold pathLinkRates
  rw [(S.sound i).link_zero (.inr m),Nat.mul_zero]

theorem path_link_modest : S.D.Modest S.pathLinkRates (v/2) := by
  refine ⟨S.path_link_off,?_⟩
  intro i
  apply (Nat.le_div_iff_mul_le (by decide : (0:Nat)<2)).mpr
  rw [Nat.mul_comm _ 2]
  have fact := SmallCore.mass_scale (S.D i).anchors w (S.D i).linkDegree
  rw [show ((S.D i).anchors.map (S.pathLinkRates i)).sum =
      w*((S.D i).anchors.map (S.D i).linkDegree).sum from fact,(S.sound i).link_sum]
  have q := Nat.mul_le_mul_left (4*w) (S.sound i).link_bound
  have t := (S.priced i).excludedTips
  change 4*w*(2*(S.D i).skeleton.length+2*(S.D i).newOrder.length)≤v at t
  rw [Nat.mul_add] at t
  have u : 4*w*(2*(S.D i).newOrder.length)≤v := by omega
  rw [show 2*(w*(2*(S.D i).linkCount))=4*w*(S.D i).linkCount by
    change 2*(w*(2*(S.D i).linkCount))=(2*2)*w*(S.D i).linkCount
    ac_rfl]
  exact Nat.le_trans q u

noncomputable def pathLinkWeights : FrozenHubCopies.SourceWeights X.hub := X.pinRow S.pathLinkRates

theorem path_link_mass (few : g≤2*v) : (X.hub.map (S.pathLinkWeights X).rowMass).sum≤(v:Rat)*(v:Rat) := by
  have m : X.hubSum S.pathLinkRates≤v*v := by
    have r := X.pin_total S.path_link_modest
    have p := Nat.mul_le_mul_right (v/2) few
    have q := Nat.mul_le_mul_right v (Nat.div_mul_le_self v 2)
    rw [Nat.mul_comm (2*v),←Nat.mul_assoc,Nat.mul_comm (v/2) 2] at p
    rw [Nat.mul_comm 2 (v/2)] at p
    exact Nat.le_trans r (Nat.le_trans p q)
  have a := Rat.natCast_le_natCast.mpr m
  rw [Rat.natCast_mul,Scaffold.hubSum,cast_sum_nat,List.map_map] at a
  rw [←List.attach_map_val]
  apply Rat.le_trans _ a
  apply rat_sum_map_le
  intro h _
  rw [(S.pathLinkWeights X).row_mass h]
  exact Rat.le_refl

theorem path_link_box : ∀ h∈X.hub,Box ((S.pathLinkWeights X).rowMass h) (1*(v:Rat)) := by
  intro h m
  have a := Rat.natCast_le_natCast.mpr (Nat.le_trans (X.pin_width S.path_link_modest ⟨h,m⟩)
    (Nat.div_le_self v 2))
  rw [(S.pathLinkWeights X).row_mass ⟨h,m⟩,Rat.one_mul]
  exact ⟨Rat.le_trans (by have x : 0≤(v:Rat) := Rat.natCast_nonneg;grind) Rat.natCast_nonneg,a⟩

theorem path_link_peak (h : X.HostHub) (j : Fin h.val.pins) :
    S.pathLinkWeights X h j≤w*topCut w K v := by
  unfold pathLinkWeights Scaffold.pinRow sitePrice pathLinkRates
  apply Nat.mul_le_mul_left
  apply Nat.le_trans ((S.sound _).link_degree_le _)
  apply S.cap
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp (X.pin_site_original h j)
  intro u
  exact ((S.sound _).pinsExact _ _ |>.mp m).2.1 ((S.sound _).hubsInside u)

theorem path_link_pin_width (logs : 16≤v.log2) (sc : AnchorScale w K v)
    (cheap : w≤(max 2 v.log2)^2) :
    ∀ h j,S.pathLinkWeights X h j≤v/loadBits v := by
  obtain ⟨p,_,_⟩ := degree_load_bits logs
  have mx : max 2 v.log2=v.log2 := Nat.max_eq_right (by omega)
  have logbit : loadBits v≤v.log2^2 := by
    unfold loadBits
    have h := Nat.mul_le_mul_right v.log2 (show 2≤v.log2 by omega)
    rw [Nat.pow_two,Nat.mul_comm v.log2]
    omega
  have bits : w*loadBits v≤logPower v := by
    rw [logPower,mx]
    rw [mx] at cheap
    have u := Nat.mul_le_mul cheap logbit
    rw [←Nat.pow_add] at u
    exact Nat.le_trans u (Nat.pow_le_pow_right (by omega) (by decide : 2+2≤10))
  intro h j
  apply Nat.le_trans (S.path_link_peak X h j)
  apply (Nat.le_div_iff_mul_le p).mpr
  calc
    w*topCut w K v*loadBits v = topCut w K v*(w*loadBits v) := by ac_rfl
    _ ≤ topCut w K v*logPower v := Nat.mul_le_mul_left _ bits
    _ ≤ v := sc.sparse

variable {P : BulkPaint v g c} (A : BulkHubOffer P X.hub)
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D) (tag : Fin c)

noncomputable def pathLinkPrice := A.weightColumn (S.pathLinkWeights X) Q low 1 (by decide) (S.path_link_box X)

noncomputable def pathLinkColumns : List (BulkColumn v g c) :=
  (List.finRange v).map fun y => (S.pathLinkPrice X A Q low).column A.order A.unique D degree tag y

theorem path_link_columns_ready (N W r : Nat) (few : g≤2*v)
    (size : 2*(D+1)*Q≤N) (arity : D+2≤W) :
    let Y := S.pathLinkColumns X A Q low D degree tag
    Y.length=v ∧ (∀ y∈Y,y.Calibrated N ∧ y.Far (rosterHome X.hub) r ∧ y.arity+1≤W) := by
  intro Y
  refine ⟨by simp [Y,pathLinkColumns],?_⟩
  intro y m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  refine ⟨(S.pathLinkPrice X A Q low).calibrated A.order A.unique D degree tag z N few ?_,
    (S.pathLinkPrice X A Q low).far A.order A.unique D degree tag z r,arity⟩
  have coeff := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_mul] at coeff
  change ((2*(D+1):Nat):Rat)*(1*(Q:Rat))≤_
  rwa [Rat.one_mul]

end BHPT.AtomPrep.Parity.Program
