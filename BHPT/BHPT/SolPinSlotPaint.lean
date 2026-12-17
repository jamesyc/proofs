module
public import BHPT.SolPinSlotNominal

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (a : Rat) (i : Fin g) (z : Fin v)

def slotPinHubs (A : U.Scaffold v) (i : Fin g) : List A.HostHub :=
  A.hub.attach.filter fun h=>decide (h.val.guest=i)

theorem slot_pin_hubs_count (A : U.Scaffold v) (i : Fin g) :
    (slotPinHubs A i).length=(rosterIncidence A.hub (.inr i)).length := by
  simp only [slotPinHubs,rosterIncidence,List.length_map]
  have e := congrArg List.length (List.unattach_filter (l:=A.hub.attach)
    (g:=fun h=>decide (h.guest=i)) (f:=fun h=>decide (h.val.guest=i)) (hf:=fun _ _=>rfl))
  simpa only [List.length_unattach,List.unattach_attach] using e

def slotPinPairs (A : U.Scaffold v) (i : Fin g) : List (A.HostHub×Fin v) :=
  (slotPinHubs A i).flatMap fun h=>(List.finRange v).map (h,·)

theorem slot_pin_pairs_nd (A : U.Scaffold v) (i : Fin g) (nd : (A.hub.map hubKey).Nodup) :
    (slotPinPairs A i).Nodup := by
  change List.Pairwise (· ≠ ·) ((slotPinHubs A i).flatMap fun h=>(List.finRange v).map (h,·))
  rw [List.pairwise_flatMap]
  constructor
  · intro h _
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp (fun ne eq=>ne (Prod.mk.inj eq).2)
  · have hubND : A.hub.Nodup := nd.of_map _ (fun _ _ ne eq=>ne (congrArg hubKey eq))
    apply ((Decomp.attach_nd hubND).filter _).imp
    intro _ _ ne x xm y ym eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp xm
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ym
    exact ne (Prod.mk.inj eq).1

theorem slot_pin_pairs_count (A : U.Scaffold v) (i : Fin g) :
    (slotPinPairs A i).length=(slotPinHubs A i).length*v := by
  unfold slotPinPairs
  generalize slotPinHubs A i=L
  induction L with
  | nil => simp
  | cons h L ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem slot_pin_pairs_coverage (A : U.Scaffold v) (i : Fin g) (D₀ : Nat)
    (nd : (A.hub.map hubKey).Nodup) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (L : List (Fin (slotPinPairs A i).length)) (u : L.Nodup) (Y : List (Name v g))
    (inY : ∀ j∈L,Sum.inl ((slotPinPairs A i).get j).2∈Y) :
    L.length≤(D₀+2)*Y.length := by
  let p := slotPinPairs A i
  let key : Fin p.length→Name v g×A.HostHub := fun j=>(Sum.inl (p.get j).2,(p.get j).1)
  let parts := fun y : Name v g=>(slotPinHubs A i).map fun h=>(y,h)
  have inj {j k : Fin p.length} (_ : j∈L) (_ : k∈L) (e : key j=key k) : j=k := by
    apply Fin.ext
    apply (slot_pin_pairs_nd A i nd).getElem_inj.mp
    exact Prod.ext (Prod.mk.inj e).2 (Sum.inl.inj (Prod.mk.inj e).1)
  have inside (j) (mem : j∈L) : key j∈Y.flatMap parts := by
    refine List.mem_flatMap.mpr ⟨_,inY _ mem,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    have q := List.get_mem p j
    change p.get j∈(slotPinHubs A i).flatMap (fun h=>(List.finRange v).map (h,·)) at q
    obtain ⟨h,m,k⟩ := List.mem_flatMap.mp q
    obtain ⟨y,_,eq⟩ := List.mem_map.mp k
    exact (Prod.mk.inj eq).1 ▸ m
  have q := injective_image_le L (Y.flatMap parts) key u inj inside
  have b : (slotPinHubs A i).length≤D₀+2 := by
    rw [slot_pin_hubs_count]; exact Nat.le_trans (deg _) (Nat.le_add_right _ _)
  rw [Nat.mul_comm (D₀+2)]
  exact Nat.le_trans q (flatMap_length_bound Y parts _ (fun y _=>by simpa [parts] using b))

variable (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (nd : (A.hub.map hubKey).Nodup)

noncomputable def slotPinPaintColumn (a0 : 0<a) (a1 : a≤C.leaf) : BulkColumn v g 5 where
  count := (slotPinPairs A i).length
  arity := D₀+2
  key j := .inl ((slotPinPairs A i).get j).2
  coverage := slot_pin_pairs_coverage A i D₀ nd deg
  wires j :=
    let (h,y) := (slotPinPairs A i).get j
    if ne : y≠z then [BulkWinner.wire h.val y tag,.color (physicalPort (Edge.ofDistinct y z ne)) 1] else []
  width j := by
    dsimp only
    split <;> simp
  reads := by
    intro j p m
    dsimp only at m ⊢
    split at m
    next e =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · rw [BulkWinner.pair]; exact .inr rfl
      · rcases BulkGauge.edge _ _ e (1:Fin 5) with he|he
        · exact .inr (congrArg Prod.snd he).symm
        · exact .inl (congrArg Prod.fst he).symm
    · exact False.elim (List.not_mem_nil m)
  coeff j :=
    let (h,y) := (slotPinPairs A i).get j
    if y≠z then (v:Rat)⁻¹*T.slotPinAverage a i z h y else 0
  cap := (v:Rat)⁻¹
  cap0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  small j := by
    dsimp only
    split
    · have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
      have q := (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩).mul
        (T.slot_pin_average_unit a i z a0 a1 ((slotPinPairs A i).get j).1 ((slotPinPairs A i).get j).2)
      rwa [Rat.mul_one] at q
    · have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
      exact ⟨by grind,p⟩

theorem slot_pin_paint_far (a0 : 0<a) (a1 : a≤C.leaf)
    (r : Nat) (apart : ¬Within (hubIncidence (rosterHome A.hub)) (r+r) (.inr i) (.inl z)) :
    (T.slotPinPaintColumn a i z tag D₀ deg nd a0 a1).Far (rosterHome A.hub) r := by
  intro j
  let p := (slotPinPairs A i).get j
  have m := List.get_mem (slotPinPairs A i) j
  obtain ⟨h,hm,hy⟩ := List.mem_flatMap.mp m
  obtain ⟨y,_,eq⟩ := List.mem_map.mp hy
  have eqg : p.1.val.guest=i := by
    change (h,y)=(slotPinPairs A i).get j at eq
    change ((slotPinPairs A i).get j).1.val.guest=i
    rw [←eq]
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  change (if ne : p.2≠z then [BulkWinner.wire p.1.val p.2 tag,.color (physicalPort (Edge.ofDistinct p.2 z ne)) (1:Fin 5)]
    else []).Pairwise _
  split
  next ne =>
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
    intro p' hp'
    rw [List.mem_singleton.mp hp']
    rw [←eqg] at apart
    exact BulkGauge.fork (.inl (BulkWinner.pair p.1.val p.2 tag)) (BulkGauge.edge p.2 z ne 1) apart
  · exact List.Pairwise.nil

theorem slot_pin_paint_calibrated (a0 : 0<a) (a1 : a≤C.leaf) :
    (T.slotPinPaintColumn a i z tag D₀ deg nd a0 a1).Calibrated (D₀+2) := by
  have h : (slotPinPairs A i).length≤(D₀+2)*v := by
    rw [slot_pin_pairs_count,slot_pin_hubs_count]
    exact Nat.mul_le_mul_right v (Nat.le_trans (deg _) (Nat.le_add_right _ _))
  have v0 := Rat.natCast_pos.mpr J.v0
  have iv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
  refine ⟨show 0<D₀+2 by omega,?_,?_⟩
  · change (v:Rat)*(v:Rat)⁻¹≤_
    rw [iv]
    exact Rat.natCast_le_natCast.mpr (show 1≤D₀+2 by omega)
  · have p := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
      (Rat.le_of_lt (Rat.inv_pos.mpr v0))
    rw [Rat.natCast_mul,Rat.mul_assoc,iv,Rat.mul_one] at p
    exact p

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
