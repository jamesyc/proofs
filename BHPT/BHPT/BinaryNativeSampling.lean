module
public import BHPT.BinaryPathTests

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

abbrev ActualTag (R : Graph v) := {t : EdgeTag v // t.1∈R.edges}

def actualTags (R : Graph v) : List (ActualTag R) :=
  R.edges.attach.flatMap (fun e => [⟨(e.val,false),e.property⟩,⟨(e.val,true),e.property⟩])

theorem all_tags_mem (R : Graph v) (t : ActualTag R) : t∈actualTags R := by
  obtain ⟨⟨e,b⟩,h⟩ := t
  apply List.mem_flatMap.mpr
  exact ⟨⟨e,h⟩,List.mem_attach _ _,by cases b <;> simp⟩

theorem all_tags_bound (R : Graph v) : (actualTags R).length≤2*v^2 := by
  have h := injective_image_le R.edges (List.finRange (v*v)) (fun e => pairCode e.low e.high)
    R.nodup (fun _ _ eq => Subtype.ext (Prod.ext (pairCode_inj eq).1 (pairCode_inj eq).2))
    (fun _ _ => List.mem_finRange _)
  have s := flatMap_length_bound R.edges.attach
    (fun (e : {e // e∈R.edges}) => [⟨(e.val,false),e.property⟩,⟨(e.val,true),e.property⟩] : _→List (ActualTag R))
    2 (fun _ _ => by simp)
  have h' : R.edges.length≤v*v := by simpa only [List.length_finRange] using h
  apply Nat.le_trans s
  rw [List.length_attach,Nat.pow_two,Nat.mul_comm 2]
  exact Nat.mul_le_mul_right _ h'

inductive NativeExposureLabel (R : Graph v) (g : Nat) where
  | request : (Fin g×Fin v)→NativeExposureLabel R g
  | direction : ActualTag R→NativeExposureLabel R g
  | slot : (Fin g×Fin v)→NativeExposureLabel R g
  | degree : Fin v→NativeExposureLabel R g
  | path : (Fin v×Fin v)→NativeExposureLabel R g
  | witness : ActualTag R×Fin g→NativeExposureLabel R g

def nativeLabels (R : Graph v) (g : Nat) : List (NativeExposureLabel R g) :=
  (allSlots v g).map NativeExposureLabel.request ++ (actualTags R).map NativeExposureLabel.direction ++
  (allSlots v g).map NativeExposureLabel.slot ++ (List.finRange v).map NativeExposureLabel.degree ++
  (allSlots v v).map NativeExposureLabel.path ++
  (actualTags R).flatMap (fun t => (List.finRange g).map (fun i => NativeExposureLabel.witness (t,i)))

theorem native_label_mem (R : Graph v) (g : Nat) (j : NativeExposureLabel R g) :
    j∈nativeLabels R g := by
  unfold nativeLabels
  simp only [List.mem_append,List.mem_map]
  cases j with
  | request k => exact .inl (.inl (.inl (.inl (.inl ⟨k,mem_allSlots k,rfl⟩))))
  | direction t => exact .inl (.inl (.inl (.inl (.inr ⟨t,all_tags_mem R t,rfl⟩))))
  | slot k => exact .inl (.inl (.inl (.inr ⟨k,mem_allSlots k,rfl⟩)))
  | degree y => exact .inl (.inl (.inr ⟨y,List.mem_finRange _,rfl⟩))
  | path k => exact .inl (.inr ⟨k,mem_allSlots k,rfl⟩)
  | witness ti =>
    exact .inr (List.mem_flatMap.mpr ⟨ti.1,all_tags_mem R ti.1,
      List.mem_map.mpr ⟨ti.2,List.mem_finRange _,by cases ti; rfl⟩⟩)

theorem native_label_budget (R : Graph v) (g : Nat) (gs : g≤2*v) (v2 : 2≤v) :
    (nativeLabels R g).length≤v^8 := by
  have vSq : 4≤v^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul v2 v2
  have p (j k : Nat) : v^j*v^k=v^(j+k) := (Nat.pow_add ..).symm
  have small : 2*v^2≤v^3 := by
    rw [show v^3=v^2*v from Nat.pow_succ ..,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ v2
  have vpow : v≤v^4 := calc
    v = v^1 := (Nat.pow_one v).symm
    _ ≤ v^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have vpow2 : v^2≤v^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have vpow3 : v^3≤v^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have A : (actualTags R).length≤v^3 := Nat.le_trans (all_tags_bound R) small
  have B : g*v≤v^3 := Nat.le_trans (by simpa only [Nat.mul_assoc,Nat.pow_two] using Nat.mul_le_mul_right v gs) small
  have H : g≤v^2 := Nat.le_trans gs (by
    have h := Nat.mul_le_mul_right v v2
    rwa [←Nat.pow_two] at h)
  have W := flatMap_length_bound (actualTags R)
    (fun t => (List.finRange g).map (fun i => NativeExposureLabel.witness (t,i))) g
    (fun _ _ => by simp)
  have WW := Nat.le_trans W (Nat.mul_le_mul A H)
  rw [p] at WW
  change ((actualTags R).flatMap (fun t => (List.finRange g).map
    (fun i => NativeExposureLabel.witness (t,i)))).length≤v^5 at WW
  have crude : (nativeLabels R g).length≤6*v^5 := by
    simp only [nativeLabels,List.length_append,List.length_map,List.length_finRange,slot_length]
    have t : v^4≤v^5 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [←Nat.pow_two]
    omega
  have vCube : 6≤v^3 := by
    have e := Nat.mul_le_mul vSq v2
    rw [←(show v^3=v^2*v from Nat.pow_succ ..)] at e
    omega
  have big := Nat.mul_le_mul_right (v^5) vCube
  rw [p] at big
  exact Nat.le_trans crude big

noncomputable def NativeExposureLabel.test (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (d1 : d≤1) (η1 : η≤1) :
    NativeExposureLabel R g→(Address v g→Bool)→Rat
  | .request (i,y) => score (nativeLocalTests L d0 d1 η1 (requestIndices R y i) (fun _ => indices_request_edge) .assignment)
  | .direction t => score (nativeLocalTests L d0 d1 η1 (directionIndices t.val g) (fun _ => indices_direction_edge t.property) .direction)
  | .slot (i,x) => score (nativeLocalTests L d0 d1 η1 (slotIndices R x i) (fun _ => indices_slot_edge) .slot)
  | .degree y => score (degreeTest R g y)
  | .path (y,z) => if y=z then fun _ => 0 else score (pathTest R y z g)
  | .witness (t,i) => score ((witnessCandidates L d0 d1 η1 t.val i).map Candidate.test)

def nativeWidthCap (d : Rat) : Rat :=
  let M := 4/(d*d*d)
  10+2*M+38*M*M

def ExposureBound.weaken {α : Type} [DecidableEq α] {L : List α} {p : α→Rat} {q A B : Rat}
    {f : (α→Bool)→Rat} (E : ExposureBound L p q A f) (q0 : 0≤q) (le : A≤B) :
    ExposureBound L p q B f :=
  ⟨E.width,fun a ha => ⟨(E.each a ha).1,
    Rat.le_trans (E.each a ha).2 (Rat.mul_le_mul_of_nonneg_right le q0)⟩,
    Rat.le_trans E.square (Rat.mul_le_mul_of_nonneg_right le q0)⟩

theorem all_native_tests (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (v0 : 0<v) (j : NativeExposureLabel R g) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) (nativeWidthCap d) (j.test L d0 d1 η1)) := by
  let M : Rat := 4/(d*d*d)
  have m0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  have m2 : 0≤M*M := Rat.mul_nonneg m0 m0
  have vp := Rat.natCast_pos.mpr v0
  have q0 := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have le : M+2*2*M*M≤nativeWidthCap d := by
    have h := Rat.mul_nonneg (by decide : (0:Rat)≤34) m2
    change _≤10+2*M+38*M*M
    grind
  have d3 : 3≤nativeWidthCap d := by
    have one := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤38) m0) m0
    change _≤10+2*M+38*M*M
    grind
  have d2 : 2≤nativeWidthCap d := Rat.le_trans (by decide) d3
  cases j with
  | request ij =>
    obtain ⟨i,y⟩ := ij
    obtain ⟨p⟩ := request_native_width L d0 d1 η1 y i
    exact ⟨p.weaken q0 le⟩
  | direction t =>
    obtain ⟨p⟩ := direction_native_width L d0 d1 η1 t.val t.property
    exact ⟨p.weaken q0 le⟩
  | slot ix =>
    obtain ⟨i,x⟩ := ix
    obtain ⟨p⟩ := slot_native_width L d0 d1 η1 x i
    exact ⟨p.weaken q0 le⟩
  | degree y =>
    obtain ⟨p⟩ := degree_exposure L d0 d1 η1 y
    exact ⟨p.weaken q0 d2⟩
  | path yz =>
    obtain ⟨y,z⟩ := yz
    change Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) (nativeWidthCap d) (if y=z then fun _ => 0 else score (pathTest R y z g)))
    by_cases e : y=z
    · rw [ite_eq_left e]
      refine ⟨⟨fun _ => 0,fun _ _ => ⟨fun _ => ⟨by grind,by grind⟩,
          Rat.mul_nonneg (by grind) q0⟩,?_⟩⟩
      simp only [Rat.mul_zero,rat_sum_const]
      exact Rat.mul_nonneg (by grind) q0
    · rw [ite_eq_right e]
      obtain ⟨p⟩ := path_exposure R y z L d0 d1 η1 e
      exact ⟨p.weaken q0 d3⟩
  | witness ti =>
    obtain ⟨t,i⟩ := ti
    obtain ⟨p⟩ := witness_native_width L d0 d1 η1 t.val i
    have q : 2*M+38*M*M≤nativeWidthCap d := by change _≤10+2*M+38*M*M; grind
    exact ⟨p.weaken q0 q⟩

/-- The one joint experiment used for all native S receipts. It
includes both senses of a physical edge even though exactly one is
subsequently selected. No orientation repairs have been applied yet. -/
theorem choose_native_exposure (d ε : Rat) (d0 : 0<d) (d1 : d≤1) (ε0 : 0<ε) :
    ∃ N₀ : Nat,∀ v≥N₀,∀ {g : Nat} (R : Graph v) (Q : List (Request v g))
      (allow : Fin g×Fin v→Bool) (a : EdgeTag v→Fin g→Rat) (η : Rat)
      (L : NativeBinary R Q allow a d η) (η1 : η≤1),
      ∃ ω∈outcomes (allAddresses R g),∀ j : NativeExposureLabel R g,
        Box (j.test L d0 d1 η1 ω-
          expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
            (j.test L d0 d1 η1)) ε := by
  let M := 4/(d*d*d)
  have m0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  have m2 : 0≤38*M*M := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤38) m0) m0
  have A0 : 0≤nativeWidthCap d := by change _≤10+2*M+38*M*M; grind
  obtain ⟨N₀,he⟩ := initial_terminal_sample 8 (nativeWidthCap d) ε A0 ε0
  refine ⟨N₀+2,?_⟩
  intro v hv g R Q allow a η L η1
  have v2 : 2≤v := by omega
  let f j := NativeExposureLabel.test L d0 d1 η1 j
  let C j := Classical.choice (all_native_tests L d0 d1 η1 (by omega) j)
  obtain ⟨ω,hω,passing⟩ := he v (by omega) (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
    (nativeLabels R g) f (fun j => (C j).width) (allAddr_nd R g)
    (native_law_valid L d0 d1 η1) (native_label_budget R g L.guest_size v2)
    (fun j _ a ha => (C j).each a ha) (fun j _ => (C j).square)
  exact ⟨ω,hω,fun j => by
    obtain ⟨lo,hi⟩ := passing j (native_label_mem R g j)
    exact ⟨Rat.le_of_lt lo,Rat.le_of_lt hi⟩⟩

end BHPT.TerminalMoments
