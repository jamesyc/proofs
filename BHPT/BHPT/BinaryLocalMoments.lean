module
public import BHPT.BinaryLocalReads

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

theorem LocalRead.addresses (R : Graph v) (s : LocalRead)
    (t : Term v g) (he : t.edge∈R.edges) :
    (s.bits t).map Prod.fst⊆allAddresses R g := by
  intro b hb
  cases s
  · simp only [LocalRead.bits,Term.assignmentBits,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false] at hb
    exact hb.elim (fun e => e ▸ allAddr_edge he) (fun e => e ▸ allAddr_slot R _)
  · simp only [LocalRead.bits,Term.slotBits,List.map_cons,List.map_nil,List.mem_singleton] at hb
    exact hb ▸ allAddr_slot R _
  · simp only [LocalRead.bits,Term.dirBits,List.map_cons,List.map_nil,List.mem_singleton] at hb
    exact hb ▸ allAddr_edge he

theorem native_unreserve_ne (d1 : d≤1) : 1-nativeReserve d≠0 := by
  have hi := nativeReserve_upper d1
  grind

theorem native_dir_ne (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (η1 : η≤1) (t : EdgeTag v) (he : t.1∈R.edges) (i : Fin g) :
    (nativeTerm a t i).dirProb (nativeEdgeProb a)≠0 := by
  have low := (native_probability_bounds L d0 η1 he i).1
  have pos : 0<d*d/2 := Rat.mul_pos (Rat.mul_pos d0 d0) (Rat.inv_pos.mpr (by decide))
  exact Rat.ne_of_gt (by grind)

theorem request_stock_mean (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (d1 : d≤1) (η1 : η≤1) (y : Fin v) (i : Fin g) :
    expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (score (nativeLocalTests L d0 d1 η1 (requestIndices R y i) (fun _ => indices_request_edge) .assignment)) =
      requestMass R a y i := by
  let F := requestIndices R y i
  have e := funext (native_local_terms_score L d0 d1 η1 F (fun _ => indices_request_edge) .assignment)
  rw [e]
  let T := F.map (fun t => nativeTerm a t.1 t.2)
  have h := assigned_sum_mean (nativeEdgeProb a) (nativeReserve d) (allAddresses R g) (allAddr_nd R g)
    T (native_unreserve_ne d1) (fun t ht => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      have he := indices_request_edge hq
      exact ⟨native_dir_ne L d0 η1 _ he _,LocalRead.addresses R .assignment _ he⟩)
  unfold T at h
  simp only [List.map_map,Function.comp_def,directedWeight] at h
  simp only [nativeWeight,LocalRead.bits]
  rw [h]
  simp only [requestMass,F,requestIndices,List.map_map,Function.comp_def,nativeTerm]

theorem direction_stock_mean (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (d1 : d≤1) (η1 : η≤1) (t : EdgeTag v) (he : t.1∈R.edges) :
    expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (score (nativeLocalTests L d0 d1 η1 (directionIndices t g) (fun _ => indices_direction_edge he) .direction)) =
      undirectedMass a t.1 := by
  let F := directionIndices t g
  have f := funext (native_local_terms_score L d0 d1 η1 F (fun _ => indices_direction_edge he) .direction)
  rw [f]
  let T := F.map (fun s => nativeTerm a s.1 s.2)
  have b := mass_dir_lower L (Rat.le_of_lt d0) (t := t) he
  have c := mass_dir_lower L (Rat.le_of_lt d0) (t := t.flip) he
  have sq := Rat.mul_pos d0 d0
  have z0 : 0<undirectedMass a t.1 := by
    obtain ⟨e,h⟩ := t
    cases h <;> simp only [EdgeTag.flip, Bool.not_false,Bool.not_true] at b c ⊢ <;>
      unfold undirectedMass <;> grind
  have exactMean := same_direction_mean (nativeEdgeProb a) (nativeReserve d) (allAddresses R g)
    (allAddr_nd R g) T (directionMass a t) (undirectedMass a t.1) (by grind) z0
    (native_unreserve_ne d1) (fun s hs => by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
      exact ⟨native_term_ratio a t i z0,LocalRead.addresses R .direction _ he⟩)
    (by simp only [T,F,directionIndices,directionMass,List.map_map,Function.comp_def,nativeTerm])
  simpa only [T,List.map_map,Function.comp_def,preDirectionWeight,LocalRead.bits,nativeWeight] using exactMean

theorem slot_stock_mean (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (d1 : d≤1) (η1 : η≤1) (x : Fin v) (i : Fin g) :
    expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (score (nativeLocalTests L d0 d1 η1 (slotIndices R x i) (fun _ => indices_slot_edge) .slot)) =
      slotMass R a x i/(1-nativeReserve d) := by
  let F := slotIndices R x i
  have e := funext (native_local_terms_score L d0 d1 η1 F (fun _ => indices_slot_edge) .slot)
  rw [e]
  let T := F.map (fun t => nativeTerm a t.1 t.2)
  have h := exposedSlot_sum_mean (nativeEdgeProb a) (nativeReserve d) (allAddresses R g) (allAddr_nd R g)
    T (native_unreserve_ne d1) (fun t ht => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      have he := indices_slot_edge hq
      exact ⟨native_dir_ne L d0 η1 _ he _,LocalRead.addresses R .slot _ he⟩)
  simp only [T,List.map_map,Function.comp_def,exposedSlotWeight] at h
  simp only [nativeWeight,LocalRead.bits]
  rw [h]
  simp only [slotMass,F,slotIndices,List.map_map,Function.comp_def,nativeTerm,Rat.div_def]
  rw [Rat.mul_comm _ (1-nativeReserve d)⁻¹,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [Rat.mul_comm]

theorem local_width_common (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (v0 : 0<v) (F : List (NativeIndex v g)) (valid : ∀ t∈F,t.1.1∈R.edges) (s : LocalRead)
    (nd : F.Nodup) (size : F.length≤2*v)
    (single : ∀ b (t u : NativeIndex v g),t∈F→u∈F→
      b∈(s.bits (nativeTerm a t.1 t.2)).map Prod.fst →
      b∈(s.bits (nativeTerm a u.1 u.2)).map Prod.fst → t=u) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) (4/(d*d*d)+2*2*(4/(d*d*d))*(4/(d*d*d)))
      (score (nativeLocalTests L d0 d1 η1 F valid s))) := by
  let M := 4/(d*d*d)
  have M0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  exact isolated_exposure_bound _ _ v 2 2 M v0 M0 (allAddr_nd R g) (native_law_valid L d0 d1 η1)
    _ (by simpa only [nativeLocalTests,List.length_map,List.length_attach] using size)
    (native_local_legal L d0 d1 η1 F valid s) (fun b _ => isolated_local_terms L d0 d1 η1 F valid s nd single b)

theorem request_native_width (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (y : Fin v) (i : Fin g) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) (4/(d*d*d)+2*2*(4/(d*d*d))*(4/(d*d*d)))
      (score (nativeLocalTests L d0 d1 η1 (requestIndices R y i) (fun _ => indices_request_edge) .assignment))) := by
  have size := incident_tag_bound R y
  exact local_width_common L d0 d1 η1 (Nat.zero_lt_of_lt y.isLt) _ _ _
    (nodup_key_of_injective_on _ _ (incident_tags_nd R y) (fun _ _ eq => congrArg Prod.fst eq))
    (by simp only [requestIndices,List.length_map]; omega) (request_read_isolated R a y i)

theorem direction_native_width (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (t : EdgeTag v) (he : t.1∈R.edges) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) (4/(d*d*d)+2*2*(4/(d*d*d))*(4/(d*d*d)))
      (score (nativeLocalTests L d0 d1 η1 (directionIndices t g) (fun _ => indices_direction_edge he) .direction))) :=
  local_width_common L d0 d1 η1 (Nat.zero_lt_of_lt t.arc.1.isLt) _ _ _
    (nodup_key_of_injective_on _ _ (List.nodup_finRange g) (fun _ _ eq => congrArg Prod.snd eq))
    (by simpa only [directionIndices,List.length_map,List.length_finRange] using L.guest_size)
    (direction_read_isolated a t)

theorem slot_native_width (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (x : Fin v) (i : Fin g) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) (4/(d*d*d)+2*2*(4/(d*d*d))*(4/(d*d*d)))
      (score (nativeLocalTests L d0 d1 η1 (slotIndices R x i) (fun _ => indices_slot_edge) .slot))) := by
  have size := incident_tag_bound R x
  have flip {t u : EdgeTag v} (e : t.flip=u.flip) : t=u := by
    have h := congrArg EdgeTag.flip e
    simpa only [EdgeTag.flip,Bool.not_not,Prod.eta] using h
  exact local_width_common L d0 d1 η1 (Nat.zero_lt_of_lt x.isLt) _ _ _
    (nodup_key_of_injective_on _ _ (incident_tags_nd R x) (fun _ _ eq => flip (congrArg Prod.fst eq)))
    (by simp only [slotIndices,List.length_map]; omega) (slot_read_isolated R a x i)

end BHPT.TerminalMoments
