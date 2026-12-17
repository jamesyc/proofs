module
public import BHPT.BinaryNativeWeights
public import BHPT.ChainPartition

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

private theorem remove_one_length {α β : Type} [DecidableEq β] (L : List α) (key : α→β)
    (nd : (L.map key).Nodup) (x : β) :
    L.length≤(L.filter (fun a => decide (key a≠x))).length+1 := by
  let p (a : α) := decide (key a=x)
  have d : ((L.map key).filter (fun b => decide (b=x))).Nodup := nd.filter _
  have size := d.length_le_of_subset (l₂ := [x]) (fun {b} hb => by
    have e : b=x := of_decide_eq_true (List.mem_filter.mp hb).2
    simp [e])
  rw [List.filter_map,List.length_map] at size
  have s : (L.filter p).length≤1 := size
  have exactLen := Graph.length_filter_split L p
  have e : (fun a => !p a)=(fun a => decide (key a≠x)) := by
    funext a
    simp [p]
  rw [e] at exactLen
  omega

def witnessGuests (Q : List (Request v g)) (allow : Fin g×Fin v→Bool) (task : EdgeTag v)
    (i : Fin g) : List (Fin g) :=
  (guestsAt Q allow task).filter (fun j => decide (j≠i))

def witnessTags (R : Graph v) (allow : Fin g×Fin v→Bool) (task : EdgeTag v) (i j : Fin g) :
    List (EdgeTag v) :=
  (commonTags R allow task.arc.1 i j).filter (fun t => decide (t.arc.2≠task.arc.2))

def witnessSources (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (task : EdgeTag v) (i : Fin g) : List (Fin g×EdgeTag v) :=
  (witnessGuests Q allow task i).flatMap (fun j => (witnessTags R allow task i j).map (fun t => (j,t)))

def witnessKey (q : Fin g×EdgeTag v) : Fin g×Fin v := (q.1,q.2.arc.2)

theorem witness_source_keys (R : Graph v) (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (task : EdgeTag v) (i : Fin g) :
    ((witnessSources R Q allow task i).map witnessKey).Nodup := by
  rw [witnessSources,List.map_flatMap]
  apply List.pairwise_flatMap.mpr
  let J := witnessGuests Q allow task i
  have jnd : J.Nodup := ((List.nodup_finRange g).filter _).filter _
  refine ⟨?_,?_⟩
  · intro j _
    let L := witnessTags R allow task i j
    have lND : L.Nodup := ((incident_tags_nd R task.arc.1).filter _).filter _
    rw [List.map_map]
    apply nodup_key_of_injective_on _ _ lND
    intro t u ht hu eq
    apply unique_incident_tip
    · exact (List.mem_filter.mp (List.mem_filter.mp ht).1).1
    · exact (List.mem_filter.mp (List.mem_filter.mp hu).1).1
    · change (j,t.arc.2)=(j,u.arc.2) at eq
      exact congrArg (fun q : Fin g×Fin v => q.2) eq
  · exact jnd.imp (fun {j k} ne r hr s hs eq => by
      obtain ⟨j',hj',er⟩ := List.mem_map.mp hr
      obtain ⟨k',hk',es⟩ := List.mem_map.mp hs
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hj'
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hk'
      exact ne (congrArg Prod.fst (er.trans (eq.trans es.symm))))

theorem member_witness_sources {task : EdgeTag v} {i : Fin g} {q : Fin g×EdgeTag v}
    (h : q∈witnessSources R Q allow task i) :
    i≠q.1 ∧ task.arc.2≠q.2.arc.2 ∧ q.2∈incidentTags R task.arc.1 ∧
    (q.2.arc.1,q.1)∈Q ∧ allow (q.1,q.2.arc.2)=true ∧
    allow (i,q.2.arc.2)=true ∧ allow (q.1,task.arc.2)=true := by
  obtain ⟨j,hj,z⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp z
  obtain ⟨jmem,jne⟩ := List.mem_filter.mp hj
  obtain ⟨tm,tne⟩ := List.mem_filter.mp ht
  have J := Bool.and_eq_true_iff.mp (List.mem_filter.mp jmem).2
  have Z := Bool.and_eq_true_iff.mp (List.mem_filter.mp tm).2
  have y := (List.mem_filter.mp tm).1
  exact ⟨Ne.symm (of_decide_eq_true jne),Ne.symm (of_decide_eq_true tne),y,
    by simpa only [incident_tag_tail y] using of_decide_eq_true J.1,Z.2,Z.1,J.2⟩

theorem witness_rectangle_sizes (L : NativeBinary R Q allow a d η)
    {task : EdgeTag v} (he : task.1∈R.edges) (i : Fin g) :
    d*(v:Rat)-1≤((witnessGuests Q allow task i).length:Rat) ∧
    (∀ j,d*(v:Rat)-1≤((witnessTags R allow task i j).length:Rat)) := by
  have guests := remove_one_length (guestsAt Q allow task) id
    (by rw [List.map_id]; exact (List.nodup_finRange g).filter (eligible Q allow task)) i
  have gLess := Rat.natCast_le_natCast.mpr guests
  rw [Rat.natCast_add,Rat.natCast_ofNat] at gLess
  change ((guestsAt Q allow task).length:Rat)≤((witnessGuests Q allow task i).length:Rat)+1 at gLess
  have left := L.legal_guests task he
  exact ⟨by grind,fun j => by
    have nd : ((commonTags R allow task.arc.1 i j).map (fun t => t.arc.2)).Nodup :=
      (incident_tip_nodup R task.arc.1).sublist ((List.filter_sublist ..).map _)
    have h := Rat.natCast_le_natCast.mpr
      (remove_one_length (commonTags R allow task.arc.1 i j) (fun t => t.arc.2) nd task.arc.2)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at h
    change ((commonTags R allow task.arc.1 i j).length:Rat)≤
      ((witnessTags R allow task i j).length:Rat)+1 at h
    have right := L.masks task.arc.1 i j
    grind⟩

def witnessCandidate (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (task : EdgeTag v) (i : Fin g) (q : {q // q∈witnessSources R Q allow task i}) :
    Candidate task.arc.1 i task.arc.2 := by
  obtain ⟨dGuest,dTip,hTag,_,_,_,_⟩ := member_witness_sources q.property
  have he := incident_tag_edge hTag
  have tail := incident_tag_tail hTag
  refine ⟨nativeTerm a q.val.2 q.val.1,dGuest,dTip,?_,nativeWeight a d q.val.2 q.val.1/(v:Rat),?_⟩
  · obtain ⟨⟨j,e,b⟩,hq⟩ := q
    cases b
    · exact .inr ⟨tail,rfl⟩
    · exact .inl ⟨tail,rfl⟩
  · have vz : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt task.arc.1.isLt)
    exact Rat.mul_nonneg (native_weight_nonneg L d0 d1 η1 he _) (Rat.le_of_lt (Rat.inv_pos.mpr vz))

def witnessCandidates (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (task : EdgeTag v) (i : Fin g) : List (Candidate task.arc.1 i task.arc.2) :=
  (witnessSources R Q allow task i).attach.map (witnessCandidate L d0 d1 η1 task i)

theorem candidate_keys (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1) (η1 : η≤1)
    (task : EdgeTag v) (i : Fin g) :
    ((witnessCandidates L d0 d1 η1 task i).map Candidate.key).Nodup := by
  unfold witnessCandidates
  rw [List.map_map]
  change (((witnessSources R Q allow task i).attach).map (witnessKey ∘ Subtype.val)).Nodup
  rw [←List.map_map,List.attach_map_subtype_val]
  exact witness_source_keys R Q allow task i

theorem candidate_normalized_bound (L : NativeBinary R Q allow a d η)
    (d0 : 0<d) (d1 : d≤1) (η1 : η≤1) (task : EdgeTag v) (i : Fin g)
    (c : Candidate task.arc.1 i task.arc.2) (hc : c∈witnessCandidates L d0 d1 η1 task i) :
    c.weight≤(4/(d*d*d))*((v:Rat)⁻¹)*((v:Rat)⁻¹) := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have he := incident_tag_edge (member_witness_sources q.property).2.2.1
  have vz : 0<(v:Rat) := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt task.arc.1.isLt)
  simpa only [witnessCandidate,Rat.div_def] using Rat.mul_le_mul_of_nonneg_right
    (native_weight_bound L d0 d1 η1 he q.val.1) (Rat.le_of_lt (Rat.inv_pos.mpr vz))

end BHPT.TerminalMoments
