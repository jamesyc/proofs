module
public import BHPT.BinaryLocalMoments

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

theorem tags_same_physical {t u : EdgeTag v} (h : t.1=u.1) : t.arc=u.arc ∨ t.arc=u.arc.swap := by
  obtain ⟨e,b⟩ := t
  obtain ⟨f,c⟩ := u
  change e=f at h
  subst f
  cases b <;> cases c <;> (first | exact .inl rfl | exact .inr rfl)

theorem tag_sample_membership (R : Graph v) (ω : Address v g→Bool) (t : EdgeTag v)
    (he : t.1∈R.edges) : t.arc∈sampleArcs R ω ↔ ω (.inl t.1)=t.2 := by
  constructor
  · intro h
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    have h' : EdgeTag.arc (v := v) (e,ω (.inl e))=t.arc := eq
    have eTag := EdgeTag.arc_inj h'
    have fst : e=t.1 := congrArg Prod.fst eTag
    exact fst ▸ congrArg Prod.snd eTag
  · intro h
    exact List.mem_map.mpr ⟨t.1,he,by change EdgeTag.arc (v := v) (t.1,ω (.inl t.1))=t.arc; rw [h]⟩

def degreeTest (R : Graph v) (g : Nat) (y : Fin v) : List (TestTerm (Address v g)) :=
  (incidentTags R y).map fun e =>
    ⟨[(.inl e.1,e.2)],(v:Rat)⁻¹,by
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)))⟩

theorem incident_tag_physical_unique {R : Graph v} {y : Fin v} {t u : EdgeTag v}
    (ht : t∈incidentTags R y) (hu : u∈incidentTags R y) (p : t.1=u.1) : t=u := by
  rcases tags_same_physical p with h|h
  · exact EdgeTag.arc_inj h
  · have h' : u.arc.2=y := (congrArg Prod.fst h).symm.trans (incident_tag_tail ht)
    exact False.elim (directed_loopless u.1 u.2 ((incident_tag_tail hu).trans h'.symm))

theorem degree_test_exact (R : Graph v) (ω : Address v g→Bool) (y : Fin v) :
    score (degreeTest R g y) ω=(Orientation.out (sampleArcs R ω) y:Rat)/(v:Rat) := by
  let p (e : EdgeTag v) := decide (ω (.inl e.1)=e.2)
  let L := (incidentTags R y).filter p
  let A := (sampleArcs R ω).filter (outgoingMask y)
  have a : (L.map EdgeTag.arc).Perm A := by
    have a_nd : A.Nodup := (sample_arcs_nd R ω).filter _
    apply (List.perm_ext_iff_of_nodup (nodup_key_of_injective_on L _ ((incident_tags_nd R y).filter _)
      (fun _ _ h => EdgeTag.arc_inj h)) a_nd).mpr
    intro b
    constructor
    · intro hb
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
      obtain ⟨he,hp⟩ := List.mem_filter.mp ht
      exact List.mem_filter.mpr ⟨(tag_sample_membership R ω t (incident_tag_edge he)).mpr
        (of_decide_eq_true hp),decide_eq_true (incident_tag_tail he)⟩
    · intro hb
      obtain ⟨hm,hy⟩ := List.mem_filter.mp hb
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      let t : EdgeTag v := (e,ω (.inl e))
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr
        ⟨incident_tag_backward R y t he (of_decide_eq_true hy),decide_eq_true rfl⟩,rfl⟩
  have sizes := a.length_eq
  rw [List.length_map] at sizes
  unfold score degreeTest TestTerm.score
  rw [List.map_map]
  simp only [Function.comp_def,takes,List.all_cons,List.all_nil,Bool.and_true]
  have eq : (fun e : EdgeTag v => ((v:Rat)⁻¹)*indicator (validBit (some e.2) (ω (.inl e.1))))=
      (fun e => if p e then ((v:Rat)⁻¹) else 0) := by
    funext e
    by_cases h : ω (.inl e.1)=e.2
    · simp [p,indicator,validBit,h]
    · simp [p,indicator,validBit,h,Ne.symm h,Rat.mul_zero]
  rw [eq,←sum_filter_as_ite,rat_sum_const]
  change (L.length:Rat)*((v:Rat)⁻¹)=(A.length:Rat)/(v:Rat)
  rw [sizes]
  rfl

theorem degree_exposure (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (y : Fin v) :
    Nonempty (ExposureBound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
      ((v:Rat)⁻¹) 2 (score (degreeTest R g y))) := by
  have iso b : (((degreeTest R g y).filter (fun t => t.inspects b)).length)≤1 := by
    unfold degreeTest
    rw [List.filter_map,List.length_map]
    apply singleton_count_by_unique _ (incident_tags_nd R y)
    intro e f he hf b₀ b₁
    have h (t : EdgeTag v) (hb : ((fun (r : TestTerm (Address v g)) => r.inspects b) ∘
        fun x : EdgeTag v => ⟨[(.inl x.1,x.2)], (v:Rat)⁻¹,
          Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)))⟩) t=true) :
        b=Sum.inl t.1 := by
      have h := TestTerm.inspects_iff.mp hb
      simpa using h
    exact incident_tag_physical_unique he hf (Sum.inl.inj ((h e b₀).symm.trans (h f b₁)))
  have out := isolated_exposure_bound (allAddresses R g) (law (nativeEdgeProb a) (nativeReserve d))
    v 1 1 1 (Nat.zero_lt_of_lt y.isLt) (by decide) (allAddr_nd R g) (native_law_valid L d0 d1 η1)
    (degreeTest R g y) (by simpa only [degreeTest,List.length_map,Nat.one_mul] using incident_tag_bound R y)
    (fun t ht => by obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht; simp [Rat.div_def]) (fun b _ => iso b)
  simpa only [Rat.natCast_ofNat,Rat.one_mul,show (1:Rat)+1=2 by grind] using out

theorem degree_test_mean (R : Graph v) (p : Edge v→Rat) (ρ : Rat) (y : Fin v) :
    expectation (law p ρ) (allAddresses R g) (score (degreeTest R g y)) =
      ((v:Rat)⁻¹) * ((incidentTags R y).map fun t => prescribedWeight (p t.1) (some t.2)).sum := by
  unfold score degreeTest
  rw [expectation_sum]
  simp only [List.map_map,Function.comp_def]
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change expectation (law p ρ) (allAddresses R g) (fun ω =>
    ((v:Rat)⁻¹)*indicator (takes [(.inl t.1,t.2)] ω))=_
  rw [exp_scale,joint_event _ _ _ (allAddr_nd R g) (by simp)]
  · simp [law]
  · intro b hb
    have e : b=.inl t.1 := by simpa using hb
    exact e ▸ allAddr_edge (incident_tag_edge ht)

theorem native_degree_mean (L : NativeBinary R Q allow a d η) (d0 : 0<d) (η0 : 0≤η) (_η1 : η≤1)
    (y : Fin v) :
    Box (expectation (law (nativeEdgeProb a) (nativeReserve d)) (allAddresses R g) (score (degreeTest R g y))-
      ((load Q Prod.fst y:Nat):Rat)/(v:Rat)) (3*η) := by
  let row := incidentTags R y
  let b t := directionMass a t
  have e : (((incidentTags R y).map b).sum) =
      ((List.finRange g).map (fun i => requestMass R a y i)).sum := by
    exact rat_sum_map_swap row (List.finRange g) a
  have tbound : Box (((List.finRange g).map (fun i => requestMass R a y i)).sum-
      ((load Q Prod.fst y:Nat):Rat)) ((g:Rat)*η) := by
    let μ i : Rat := indicator (decide ((y,i)∈Q))
    have small i : Box (requestMass R a y i-μ i) η := by
      by_cases h : (y,i)∈Q
      · have h' := L.request_sum (y,i) h
        have m : μ i=1 := by simp [μ,h,indicator]
        rw [m]
        exact ⟨by grind,by grind⟩
      · have z : requestMass R a y i=0 := by
          unfold requestMass
          rw [List.map_congr_left (g := fun _ => 0) (fun t ht => by
            apply L.zero
            simp [eligible,incident_tag_tail ht,h]),rat_sum_const,Rat.mul_zero]
        simp [μ,h,indicator,z,Rat.sub_self]
        exact ⟨by grind,η0⟩
    have s := sum_box (List.finRange g) (fun i => requestMass R a y i-μ i) (fun _ => η) (fun i _ => small i)
    rw [rat_sum_map_sub,rat_sum_const,List.length_finRange,sum_indicators] at s
    have dload : count (List.finRange g) (fun i => decide ((y,i)∈Q))=load Q Prod.fst y := by
      let A := Q.filter (fun t => decide (t.1=y))
      let J := (List.finRange g).filter (fun i => decide ((y,i)∈Q))
      have perm : (A.map Prod.snd).Perm J := by
        have nd := nodup_key_of_injective_on A Prod.snd (L.requests_nd.filter _) (fun hx hz eq =>
          Prod.ext ((of_decide_eq_true (List.mem_filter.mp hx).2).trans
            (of_decide_eq_true (List.mem_filter.mp hz).2).symm) eq)
        apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange g).filter _)).mpr
        intro i
        constructor
        · rintro hi
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
          obtain ⟨hq,hy⟩ := List.mem_filter.mp hx
          have q : x.1=y := of_decide_eq_true hy
          exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (q ▸ hq)⟩
        · intro hx
          exact List.mem_map.mpr ⟨(y,i),List.mem_filter.mpr
            ⟨of_decide_eq_true (List.mem_filter.mp hx).2,decide_eq_true rfl⟩,rfl⟩
      have h := perm.length_eq
      change J.length=A.length
      exact (by simpa only [List.length_map] using h.symm)
    rwa [dload] at s
  let p (t : EdgeTag v) := prescribedWeight (nativeEdgeProb a t.1) (some t.2)
  have ob t (ht : t∈row) : Box (p t-b t) η := by
    have he := incident_tag_edge ht
    have l := mass_dir_lower L (Rat.le_of_lt d0) (t := t) he
    have r := mass_dir_lower L (Rat.le_of_lt d0) (t := t.flip) he
    have eq : undirectedMass a t.1=b t+b t.flip := by
      obtain ⟨e,h⟩ := t
      cases h
      · exact Rat.add_comm ..
      · rfl
    have sq := Rat.mul_pos d0 d0
    have z0 : 0<undirectedMass a t.1 := by dsimp [b] at eq; grind
    have e : p t = b t/undirectedMass a t.1 := by
      obtain ⟨e,h⟩ := t
      cases h
      · change 1-directionMass a (e,true)/undirectedMass a e=_
        have h := Rat.inv_mul_cancel (undirectedMass a e) (Rat.ne_of_gt z0)
        unfold b undirectedMass at *
        simp only [Rat.div_def] at *
        grind
      · rfl
    have b0 : 0≤b t := by exact Rat.le_trans (Rat.le_of_lt sq) l
    have f0 : 0≤b t.flip := by exact Rat.le_trans (Rat.le_of_lt sq) r
    rw [e,eq]
    have E := L.edge_sum t.1 he
    rw [eq] at E z0
    exact orientation_ratio_error _ _ η b0 f0 z0 E.1 E.2
  have obs := sum_box row (fun t => p t-b t) (fun _ => η) ob
  rw [rat_sum_map_sub,rat_sum_const,e] at obs
  have combined := obs.add tbound
  have eq' : (row.map p).sum-((load Q Prod.fst y:Nat):Rat)=
      ((row.map p).sum-((List.finRange g).map (fun i => requestMass R a y i)).sum)+
      (((List.finRange g).map (fun i => requestMass R a y i)).sum-((load Q Prod.fst y:Nat):Rat)) := by grind
  rw [←eq'] at combined
  have vn : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have q := Rat.le_of_lt (Rat.inv_pos.mpr vn)
  have out := (Box.abs_self ((v:Rat)⁻¹)).mul combined
  rw [degree_test_mean]
  rw [Rat.abs_of_nonneg q] at out
  have E : ((v:Rat)⁻¹)*((row.map p).sum-((load Q Prod.fst y:Nat):Rat))=
      ((v:Rat)⁻¹)*(row.map p).sum-((load Q Prod.fst y:Nat):Rat)/(v:Rat) := by
    simp only [Rat.div_def]
    grind
  rw [E] at out
  have rs : (row.length:Rat)≤(v:Rat) := Rat.natCast_le_natCast.mpr (incident_tag_bound R y)
  have gs : (g:Rat)≤2*(v:Rat) := by exact_mod_cast L.guest_size
  have a1 := Rat.mul_le_mul_of_nonneg_right rs η0
  have a2 := Rat.mul_le_mul_of_nonneg_right gs η0
  have bound := Rat.mul_le_mul_of_nonneg_left (rat_add_le a1 a2) q
  have ident := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vn)
  apply out.weaken
  grind

end BHPT.TerminalMoments
