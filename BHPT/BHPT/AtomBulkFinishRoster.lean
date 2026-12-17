module
public import BHPT.AtomBulkFinishWinner

@[expose] public section

/-! # A variable-guest demand column at a fixed host

Coin reads for a column are metered using the injective pair of
roster names. There may be many hubs in a guest, so the guest index
alone must not be treated as an injection.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat} {H : List (HubPlacement v g)}

theorem bulk_map_fin {α β : Type} (L : List α) (f : α → β) :
    (List.finRange L.length).map (fun j => f (L.get j))=L.map f := by
  have q := congrArg (List.map f) (List.ofFn_getElem (xs := L))
  rw [List.finRange,List.map_ofFn]
  rw [List.map_ofFn] at q
  exact q

theorem bulk_roster_width (H : List (HubPlacement v g)) (nd : (H.map hubKey).Nodup)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (L : List (Fin H.length)) (u : L.Nodup) (Y : List (Name v g))
    (inY : ∀ j∈L,Sum.inr (H.get j).guest∈Y) :
    L.length≤(D+1)*Y.length := by
  let key : Fin H.length→Name v g×Name v g := fun j =>
    (Sum.inr (H.get j).guest,Sum.inl (H.get j).site)
  let parts := fun x => (rosterIncidence H x).map fun y => (x,y)
  have inject {i j : Fin H.length} (_ : i∈L) (_ : j∈L) (e : key i=key j) : i=j := by
    obtain ⟨gi,si⟩ := Prod.mk.inj e
    have eq : hubKey (H.get i)=hubKey (H.get j) :=
      Prod.ext (Sum.inr.inj gi) (Sum.inl.inj si)
    have hi : i.val<(H.map hubKey).length := by simp
    have hj : j.val<(H.map hubKey).length := by simp
    apply Fin.ext
    apply (nd.getElem_inj (hi := hi) (hj := hj)).mp
    rw [List.getElem_map,List.getElem_map]
    exact eq
  have inside (i) (m : i∈L) : key i∈Y.flatMap parts := by
    have q : hubIncidence (rosterHome H) (.inr (H.get i).guest) (.inl (H.get i).site) :=
      ⟨_,List.get_mem H i,rfl,rfl⟩
    exact List.mem_flatMap.mpr ⟨_,inY i m,List.mem_map.mpr
      ⟨_,roster_incidence_coverage H q,rfl⟩⟩
  have p := injective_image_le L (Y.flatMap parts) key u inject inside
  rw [Nat.mul_comm]
  exact Nat.le_trans p (flatMap_length_bound Y parts (D+1) (fun x _ => by
    simp only [parts,List.length_map]
    exact Nat.le_succ_of_le (degree x)))

theorem bulk_roster_length (H : List (HubPlacement v g)) (nd : (H.map hubKey).Nodup)
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D) :
    H.length≤(D+1)*g := by
  have h := bulk_roster_width H nd D degree _ (List.nodup_finRange _)
    ((List.finRange g).map Sum.inr) (fun i _ => List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)
  simpa using h

structure BulkHubPrice (H : List (HubPlacement v g)) where
  weight : HubPlacement v g→Rat
  cap : Rat
  cap0 : 0≤cap
  small : ∀ h∈H,Box (weight h*(h.pins:Rat)⁻¹) cap

namespace BulkHubPrice
variable (W : BulkHubPrice H)

/-- Concrete column cap from the roster's own minimum fibre. The
absolute weight bound can vary with the guest family; the only
read-amplification cost is `L*Q`. -/
def ofTotal (H : List (HubPlacement v g)) (pos : ∀ h∈H,0<h.pins)
    (Q : Nat) (floor : ∀ h∈H,v≤Q*h.pins)
    (w : HubPlacement v g→Rat) (L : Rat) (L0 : 0≤L)
    (bound : ∀ h∈H,Box (w h) (L*(v:Rat))) : BulkHubPrice H where
  weight := w
  cap := L*(Q:Rat)
  cap0 := Rat.mul_nonneg L0 Rat.natCast_nonneg
  small := by
    intro h m
    have q := Rat.natCast_pos.mpr (pos h m)
    have z := Rat.le_of_lt (Rat.inv_pos.mpr q)
    have b : Box (h.pins:Rat)⁻¹ (h.pins:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
    have g := Rat.natCast_le_natCast.mpr (floor h m)
    rw [Rat.natCast_mul] at g
    have t := Rat.mul_le_mul_of_nonneg_right g z
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt q),Rat.mul_one] at t
    apply ((bound h m).mul b).weaken
    rw [Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left t L0

/-- The multiplier can be a polylogarithm, whereas the loss from the
merge will be paid against the much smaller total genuine intensity. -/
theorem fee (v0 : 0<v) (h : HubPlacement v g) (m : h∈H) :
    Box ((v:Rat)⁻¹*(W.weight h*(h.pins:Rat)⁻¹)) ((v:Rat)⁻¹*W.cap) := by
  have a := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have pos : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  exact pos.mul (W.small h m)

def column (v0 : 0<v) (nd : (H.map hubKey).Nodup) (D : Nat)
    (degree : ∀ x,(rosterIncidence H x).length≤D)
    (tag : Fin c) (y : Fin v) : BulkColumn v g c where
  count := H.length
  key := fun i => .inr (H.get i).guest
  arity := D+1
  coverage := bulk_roster_width H nd D degree
  wires := fun i => [BulkWinner.wire (H.get i) y tag]
  width := fun _ => Nat.succ_le_succ (Nat.zero_le _)
  reads := by
    intro i z m
    rw [List.mem_singleton] at m
    rw [m,BulkWinner.pair]
    exact .inl rfl
  coeff := fun i => (v:Rat)⁻¹*(W.weight (H.get i)*((H.get i).pins:Rat)⁻¹)
  cap := (v:Rat)⁻¹*W.cap
  cap0 := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))) W.cap0
  small := fun i => W.fee v0 (H.get i) (List.get_mem H i)

variable (v0 : 0<v) (nd : (H.map hubKey).Nodup) (D : Nat)
    (degree : ∀ x,(rosterIncidence H x).length≤D) (tag : Fin c) (y : Fin v)

theorem far (r : Nat) :
    (W.column v0 nd D degree tag y).Far (rosterHome H) r := by
  intro i
  exact List.pairwise_singleton _ _

theorem calibrated (M : Nat) (house : g≤2*v)
    (bill : ((2*(D+1):Nat):Rat)*W.cap≤(M:Rat)) :
    (W.column v0 nd D degree tag y).Calibrated M := by
  have inv := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have u : (v:Rat)*((v:Rat)⁻¹*W.cap)=W.cap := by rw [←Rat.mul_assoc,inv,Rat.one_mul]
  have s : H.length≤2*(D+1)*v := by
    apply Nat.le_trans (bulk_roster_length H nd D degree)
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ house
  have cst : (1:Rat)≤((2*(D+1):Nat):Rat) := Rat.natCast_le_natCast.mpr
    (show 1≤2*(D+1) by omega)
  have am := Rat.mul_le_mul_of_nonneg_right cst W.cap0
  rw [Rat.one_mul] at am
  refine ⟨Nat.zero_lt_succ _,?_,?_⟩
  · change (v:Rat)*((v:Rat)⁻¹*W.cap)≤_
    rw [u]
    exact Rat.le_trans am bill
  · have top := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr s)
      (W.column v0 nd D degree tag y).cap0
    change (H.length:Rat)*((v:Rat)⁻¹*W.cap)≤((2*(D+1)*v:Nat):Rat)*((v:Rat)⁻¹*W.cap) at top
    rw [Rat.natCast_mul,Rat.mul_assoc,u] at top
    exact Rat.le_trans top bill

theorem score (P : BulkPaint v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c) :
    scoreOf ((W.column v0 nd D degree tag y).late P d k ω) σ=
      (v:Rat)⁻¹*(H.map (fun h => W.weight h*(h.pins:Rat)⁻¹*BulkWinner.occupied P d k ω h y)).sum := by
  unfold BulkColumn.late
  rw [BulkColumn.score,←rat_sum_map_scale]
  conv => rhs; rw [←bulk_map_fin]
  change ((List.finRange H.length).map _).sum=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (v:Rat)⁻¹*(W.weight (H.get i)*((H.get i).pins:Rat)⁻¹)*
    productValue ([BulkWinner.wire (H.get i) y tag].map (BulkWire.late P d k ω)) σ=_
  simp only [productValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    BulkWinner.observed,Rat.mul_one,Rat.mul_assoc]

end BulkHubPrice
end BHPT.AtomPrep.PinMerge
