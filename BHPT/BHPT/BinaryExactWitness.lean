module
public import BHPT.BinaryExactStocks

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat} {R : Graph v} {Q : List (Request v g)} {allow : Fin g×Fin v→Bool}
variable {a : EdgeTag v→Fin g→Rat} {d η : Rat}

theorem witness_source_reverse (task : EdgeTag v) (i : Fin g) (j : Fin g) (u : EdgeTag v)
    (gneq : i≠j) (tneq : task.arc.2≠u.arc.2)
    (tag : u∈incidentTags R task.arc.1) (req : (u.arc.1,j)∈Q)
    (good0 : allow (j,u.arc.2)=true)
    (good1 : allow (i,u.arc.2)=true) (good2 : allow (j,task.arc.2)=true) :
    (j,u)∈witnessSources R Q allow task i := by
  have y := incident_tag_tail tag
  have hJ : j∈witnessGuests Q allow task i := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (y ▸ req),good2⟩⟩,decide_eq_true gneq.symm⟩
  have hZ : u∈witnessTags R allow task i j := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨tag,Bool.and_eq_true_iff.mpr ⟨good1,good0⟩⟩,decide_eq_true tneq.symm⟩
  exact List.mem_flatMap.mpr ⟨j,hJ,List.mem_map.mpr ⟨u,hZ,rfl⟩⟩

theorem witness_bits_exact (ω : Address v g→Bool) (task u : EdgeTag v) (i j : Fin g) :
    takes ((nativeTerm a u j).witnessBits i task.arc.2) ω=true ↔
      ω (.inl u.1)=u.2 ∧ reservation ω (j,u.arc.2)=false ∧
      reservation ω (i,u.arc.2)=true ∧ reservation ω (j,task.arc.2)=true := by
  simp only [Term.witnessBits,Term.assignmentBits,takes,nativeTerm,reservation,List.cons_append,List.nil_append,
    List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,valid_bit_true]

theorem witness_candidate_score (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (ω : Address v g→Bool) (task : EdgeTag v) (i : Fin g) :
    score ((witnessCandidates L d0 d1 η1 task i).map Candidate.test) ω=
      ((v:Rat)⁻¹)*(((witnessSources R Q allow task i).filter
        (fun r => takes ((nativeTerm a r.2 r.1).witnessBits i task.arc.2) ω)).map
          (fun r => nativeWeight a d r.2 r.1)).sum := by
  unfold score witnessCandidates
  simp only [List.map_map,Function.comp_def]
  let F := witnessSources R Q allow task i
  let p (r : Fin g×EdgeTag v) := takes ((nativeTerm a r.2 r.1).witnessBits i task.arc.2) ω
  let w (r : Fin g×EdgeTag v) := nativeWeight a d r.2 r.1
  let f (r : Fin g×EdgeTag v) := w r/(v:Rat)*indicator (p r)
  change ((F.attach.map (f ∘ Subtype.val)).sum)=((v:Rat)⁻¹)*(((F.filter p).map w).sum)
  rw [←List.map_map,List.attach_map_subtype_val,sum_filter_as_ite,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold f
  cases h : p r
  · simp [indicator,Rat.mul_zero]
  · simp only [ite_true,indicator,Rat.mul_one,Rat.div_def]
    exact Rat.mul_comm ..

theorem witness_stock_normalized (L : NativeBinary R Q allow a d η) (d0 : 0<d) (d1 : d≤1)
    (η1 : η≤1) (ω : Address v g→Bool) (task : EdgeTag v) (i : Fin g) :
    ((v:Rat)⁻¹)*nativeStock R Q allow ω a d (fun t =>
      supportedTicket allow (reservation ω) (assignmentTicket (task,i)) (assignmentTicket t))=
      score ((witnessCandidates L d0 d1 η1 task i).map Candidate.test) ω := by
  let F := witnessSources R Q allow task i
  let p (r : Fin g×EdgeTag v) := takes ((nativeTerm a r.2 r.1).witnessBits i task.arc.2) ω
  let k (t : AssignmentIndex v g) :=
    supportedTicket allow (reservation ω) (assignmentTicket (task,i)) (assignmentTicket t)
  have fnd : F.Nodup := List.Pairwise.of_map witnessKey (fun _ _ h e => h (congrArg witnessKey e))
    (witness_source_keys R Q allow task i)
  have same : ((availableIndices R Q allow ω).filter k).Perm ((F.filter p).map Prod.swap) := by
    have nd : ((F.filter p).map Prod.swap).Nodup :=
      nodup_key_of_injective_on _ _ (fnd.filter _) (fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))
    apply (List.perm_ext_iff_of_nodup (((polarizedIndices_nd R ω).filter _).filter _) nd).mpr
    intro t
    constructor
    · intro ht
      obtain ⟨av,w⟩ := List.mem_filter.mp ht
      obtain ⟨po,res⟩ := List.mem_filter.mp av
      obtain ⟨he,sense⟩ := polarized_index_mem.mp po
      obtain ⟨own,free⟩ := Bool.and_eq_true_iff.mp res
      obtain ⟨req,yes⟩ := Bool.and_eq_true_iff.mp own
      obtain ⟨same,ng,nz,c1,c2,r1,r2⟩ := (supportedTicket_iff _ _ _ _).mp w
      have tag : t.1∈incidentTags R task.arc.1 := incident_tag_backward R task.arc.1 t.1 he same
      have src := witness_source_reverse task i t.2 t.1 ng.symm nz.symm tag
        (of_decide_eq_true req) yes c1 c2
      have hit := (witness_bits_exact (a := a) ω task t.1 i t.2).mpr
        ⟨sense,by simpa using free,r1,r2⟩
      exact List.mem_map.mpr ⟨t.swap,List.mem_filter.mpr ⟨src,hit⟩,by cases t; rfl⟩
    · intro ht
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hs,word⟩ := List.mem_filter.mp hq
      obtain ⟨ng,nz,tag,req,own,m1,m2⟩ := member_witness_sources hs
      obtain ⟨sense,unres,r1,r2⟩ := (witness_bits_exact (a := a) ω task q.2 i q.1).mp word
      have old : q.swap∈polarizedIndices R ω :=
        polarized_index_mem.mpr ⟨incident_tag_edge tag,sense⟩
      have ready : assignmentAccepts Q allow ω q.swap=true := Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true req,own⟩,by simpa using unres⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨old,ready⟩,
        (supportedTicket_iff _ _ _ _).mpr ⟨incident_tag_tail tag,ng.symm,nz.symm,m1,m2,r1,r2⟩⟩
  unfold nativeStock
  rw [rat_sum_perm same,List.map_map,witness_candidate_score]
  rfl

end BHPT.TerminalMoments
