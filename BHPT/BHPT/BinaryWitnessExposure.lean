module
public import BHPT.BinaryNativeCandidates

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

/-- On actual address names the nondegenerate Bernoulli law is legal,
including reservations on unused guest-tip slots. No atom of the
underlying finite sample space has an unspecified weight. -/
theorem native_law_valid (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (_η1 : η≤1) (b : Address v g) (hb : b∈allAddresses R g) :
    0≤law (nativeEdgeProb a) (nativeReserve d) b ∧
      law (nativeEdgeProb a) (nativeReserve d) b≤1 := by
  cases b with
  | inl e =>
    have he : e∈R.edges := by simpa [allAddresses] using hb
    have den0 := mass_dir_lower L (Rat.le_of_lt d0) (t := (e,true)) he
    have den1 := mass_dir_lower L (Rat.le_of_lt d0) (t := (e,false)) he
    have sq := Rat.mul_pos d0 d0
    have z : 0<undirectedMass a e := by unfold undirectedMass; grind
    have prob0 : 0≤nativeEdgeProb a e := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr z))
    have eq : nativeEdgeProb a e*undirectedMass a e=directionMass a (e,true) :=
      Rat.div_mul_cancel (Rat.ne_of_gt z)
    have prob1 : nativeEdgeProb a e≤1 := by
      apply Rat.le_of_mul_le_mul_right _ z
      rw [eq,Rat.one_mul]
      unfold undirectedMass
      grind
    exact ⟨prob0,prob1⟩
  | inr ij =>
    have lo := nativeReserve_pos d0
    have hi := nativeReserve_upper d1
    exact ⟨Rat.le_of_lt lo,by grind [law]⟩

theorem witness_native_width (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (task : EdgeTag v) (i : Fin g) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d)) ((v:Rat)⁻¹)
      (2*(4/(d*d*d))+38*(4/(d*d*d))*(4/(d*d*d)))
      (score ((witnessCandidates L d0 d1 η1 task i).map Candidate.test))) := by
  let M := 4/(d*d*d)
  have M0 : 0≤M := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.mul_pos d0 d0) d0)))
  exact witness_exposure_bound R L.guest_size (Nat.zero_lt_of_lt task.arc.1.isLt) _ (native_law_valid L d0 d1 η1)
    task.arc.1 i task.arc.2 (witnessCandidates L d0 d1 η1 task i) (candidate_keys L d0 d1 η1 task i)
    M M0 (fun t ht => candidate_normalized_bound L d0 d1 η1 task i t ht)

theorem candidate_native_mean (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (task : EdgeTag v) (i : Fin g)
    (q : {q // q∈witnessSources R Q allow task i}) :
    expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (witnessCandidate L d0 d1 η1 task i q).test.score =
        ((v:Rat)⁻¹)*(a q.val.2 q.val.1)*(nativeReserve d)*(nativeReserve d) := by
  have he := incident_tag_edge (member_witness_sources q.property).2.2.1
  have hn := member_witness_sources q.property
  let w := nativeTerm a q.val.2 q.val.1
  let u := nativeReserve d
  have support : (w.witnessBits i task.arc.2).map Prod.fst⊆allAddresses R g := by
    intro b hb
    simp only [Term.witnessBits,Term.assignmentBits,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with eq|eq|eq|eq
    · exact eq ▸ allAddr_edge he
    · exact eq ▸ allAddr_slot R _
    · exact eq ▸ allAddr_slot R _
    · exact eq ▸ allAddr_slot R _
  have lo := (native_probability_bounds L d0 η1 he q.val.1).1
  have sq : 0<d*d/2 := Rat.mul_pos (Rat.mul_pos d0 d0) (Rat.inv_pos.mpr (by decide))
  have pr : w.dirProb (nativeEdgeProb a)≠0 := Rat.ne_of_gt (by grind)
  have hu : 1-u≠0 := by have h := nativeReserve_upper d1; dsimp [u]; grind
  have eq := witness_mean (nativeEdgeProb a) u (allAddresses R g) (allAddr_nd R g)
    w i task.arc.2 hn.1 hn.2.1 support pr hu
  have factor : (witnessCandidate L d0 d1 η1 task i q).test.score =
      fun ω => ((v:Rat)⁻¹)*(w.normalized (nativeEdgeProb a) u*indicator (takes (w.witnessBits i task.arc.2) ω)) := by
    funext ω
    change (w.normalized (nativeEdgeProb a) u/(v:Rat))*
        indicator (takes (w.witnessBits i task.arc.2) ω) = _
    simp only [Rat.div_def]
    rw [Rat.mul_comm (w.normalized (nativeEdgeProb a) u) _,Rat.mul_assoc]
  rw [factor,exp_scale,eq]
  change _=_
  dsimp [w,nativeTerm,u]
  grind

theorem raw_witness_mean (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (task : EdgeTag v) (i : Fin g) :
    expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
      (score ((witnessCandidates L d0 d1 η1 task i).map Candidate.test)) =
      ((v:Rat)⁻¹) * ((witnessSources R Q allow task i).map (fun q =>
        a q.2 q.1*(nativeReserve d)*(nativeReserve d))).sum := by
  change expectation _ _
    (fun ω => (((witnessCandidates L d0 d1 η1 task i).map Candidate.test).map
      (fun t => t.score ω)).sum)=_
  rw [expectation_sum]
  unfold witnessCandidates
  simp only [List.map_map,Function.comp_def]
  have eq : ((witnessSources R Q allow task i).attach.map fun q =>
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        (witnessCandidate L d0 d1 η1 task i q).test.score) =
      (witnessSources R Q allow task i).attach.map (fun q =>
        ((v:Rat)⁻¹) * (a q.val.2 q.val.1*(nativeReserve d)*(nativeReserve d))) := by
    apply List.map_congr_left
    intro q _
    have h := candidate_native_mean L d0 d1 η1 task i q
    grind
  rw [eq]
  let f (q : Fin g×EdgeTag v) := a q.2 q.1*nativeReserve d*nativeReserve d
  let k (q : Fin g×EdgeTag v) := ((v:Rat)⁻¹)*f q
  change (((witnessSources R Q allow task i).attach.map (k ∘ Subtype.val)).sum)=_
  rw [←List.map_map,List.attach_map_subtype_val]
  exact rat_sum_map_scale _ f _

private theorem rat_rect_bound (J : List α) (L : α→List β) (h : α→β→Rat) (m w : Rat)
    (m0 : 0≤m) (w0 : 0≤w) (js : m≤(J.length:Rat))
    (ls : ∀ j∈J,m≤((L j).length:Rat)) (hs : ∀ j∈J,∀ x∈L j,w≤h j x) :
    m*m*w≤((J.flatMap (fun j => (L j).map (h j))).sum) := by
  have exp (A : List α) : ((A.flatMap (fun j => (L j).map (h j))).sum)=
      (A.map (fun j => ((L j).map (h j)).sum)).sum := by
    induction A with
    | nil => rfl
    | cons a A ih => simp [ih]
  rw [exp]
  have each j (hj : j∈J) : m*w≤((L j).map (h j)).sum := by
    have h := rat_sum_map_le (L j) (fun _ => w) (h j) (hs j hj)
    rw [rat_sum_const] at h
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ls j hj) w0) h
  have total := rat_sum_map_le J (fun _ => m*w) (fun j => ((L j).map (h j)).sum) each
  rw [rat_sum_const] at total
  have b := Rat.mul_le_mul_of_nonneg_right js (Rat.mul_nonneg m0 w0)
  grind

/-- The raw witness score has a positive *constant* mean after division
by host order. The estimate comes from the actual full rectangle
corresponding to a legal reserved-slot switch. -/
theorem raw_witness_lower (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (enough : 2≤d*(v:Rat)) (task : EdgeTag v) (he : task.1∈R.edges) (i : Fin g) :
    (d*d*d)*(nativeReserve d)*(nativeReserve d)/4≤
      expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g)
        (score ((witnessCandidates L d0 d1 η1 task i).map Candidate.test)) := by
  rw [raw_witness_mean]
  let m := d*(v:Rat)/2
  let w := (d/(v:Rat))*(nativeReserve d)*(nativeReserve d)
  have vpos := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt task.arc.1.isLt)
  have iv := Rat.le_of_lt (Rat.inv_pos.mpr vpos)
  have half : (0:Rat)<(2:Rat)⁻¹ := Rat.inv_pos.mpr (by decide)
  have m0 : 0≤m := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt d0) (Rat.le_of_lt vpos)) (Rat.le_of_lt half)
  have u0 := Rat.le_of_lt (nativeReserve_pos d0)
  have w0 : 0≤w := Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.le_of_lt d0) iv) u0) u0
  have sz := witness_rectangle_sizes L he i
  have j : m≤((witnessGuests Q allow task i).length:Rat) := by dsimp [m]; grind
  have z j (hj : j∈witnessGuests Q allow task i) : m≤((witnessTags R allow task i j).length:Rat) := by
    have h := sz.2 j
    dsimp [m]
    grind
  have rect := rat_rect_bound (witnessGuests Q allow task i) (witnessTags R allow task i)
    (fun j t => a t j*(nativeReserve d)*(nativeReserve d)) m w m0 w0 j z (fun j hj t ht => by
      have src : (j,t)∈witnessSources R Q allow task i :=
        List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨t,ht,rfl⟩⟩
      obtain ⟨_,_,tag,req,own,_,_⟩ := member_witness_sources src
      have ht' := incident_tag_edge tag
      have hp : eligible Q allow t j=true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true req,own⟩
      exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (L.legal_range t ht' j hp).1 u0) u0)
  rw [witnessSources,List.map_flatMap]
  simp only [List.map_map,Function.comp_def] 
  have mul := Rat.mul_le_mul_of_nonneg_left rect iv
  have vq := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vpos)
  have e : ((v:Rat)⁻¹)*(m*m*w)= (d*d*d)*(nativeReserve d)*(nativeReserve d)/4 := by
    dsimp [m,w]
    simp only [Rat.div_def]
    grind
  rwa [e] at mul

end BHPT.TerminalMoments
