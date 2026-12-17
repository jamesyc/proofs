module
public import BHPT.TerminalReadBank

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {α : Type} [DecidableEq α] {m v g : Nat}

def pairedGuestIndex (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (y x z : Fin v) : List (Fin g) :=
  (List.finRange g).filter fun i => decide ((y,i)∈Q) && allow (i,x) && allow (i,z)

theorem paired_guest_mem (Q : List (Request v g)) (allow : Fin g×Fin v→Bool)
    (y x z : Fin v) (i : Fin g) :
    i∈pairedGuestIndex Q allow y x z ↔ (y,i)∈Q ∧ allow (i,x)=true ∧ allow (i,z)=true := by
  simp [pairedGuestIndex,and_assoc]

theorem paired_guest_diagonal (Q : List (Request v g)) (allow : Fin g×Fin v→Bool) (e : EdgeTag v) :
    pairedGuestIndex Q allow e.arc.1 e.arc.2 e.arc.2=guestsAt Q allow e := by
  unfold pairedGuestIndex guestsAt eligible
  apply congrArg (fun t => (List.finRange g).filter t)
  funext i
  cases allow (i,e.arc.2) <;> simp

noncomputable def observedJ (P : TerminalRoster m v g) (R : Graph v)
    (allow : Fin g×Fin v→Bool) : JAddress v g→Rat
  | .legal y x z => ((pairedGuestIndex P.queue allow y x z).length:Rat)
  | .masks y i j => ((commonTags R allow y i j).length:Rat)
  | .paths y x => ((retainedNeighbors R y x).length:Rat)

theorem TerminalReadBank.observes_j (B : TerminalReadBank α m v g) (ω : α→Bool)
    (P : TerminalRoster m v g) (R : Graph v) (allow : Fin g×Fin v→Bool)
    (good : B.Realizes ω P R allow) (t : JAddress v g) :
    scoreOf (B.jTerms P.guest t) ω=observedJ P R allow t := by
  classical
  cases t with
  | legal y x z =>
    let a : Fin m→Bool := fun u => decide (P.image u=y ∧ allow (P.guest u,x)=true ∧ allow (P.guest u,z)=true)
    have nd : (((List.finRange m).filter a).map P.guest).Nodup :=
      nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
        (fun {u w} hu hw e => by
          have h₁ := of_decide_eq_true (show a u=true from (List.mem_filter.mp hu).2)
          have h₂ := of_decide_eq_true (show a w=true from (List.mem_filter.mp hw).2)
          exact P.no_repeat (h₁.1.trans h₂.1.symm) e)
    have p : (((List.finRange m).filter a).map P.guest).Perm (pairedGuestIndex P.queue allow y x z) := by
      apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr
      intro i
      change i∈(((List.finRange m).filter a).map P.guest) ↔ i∈pairedGuestIndex P.queue allow y x z
      rw [paired_guest_mem]
      simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,a,decide_eq_true_eq]
      constructor
      · rintro ⟨u,⟨atY,allowX,allowZ⟩,rfl⟩
        exact ⟨List.mem_map.mpr ⟨u,List.mem_finRange _,Prod.ext atY rfl⟩,allowX,allowZ⟩
      · rintro ⟨mem,allowX,allowZ⟩
        obtain ⟨u,_,eq⟩ := List.mem_map.mp mem
        have im : P.image u=y := congrArg Prod.fst eq
        have gu : P.guest u=i := congrArg Prod.snd eq
        exact ⟨u,⟨im,gu.symm ▸ allowX,gu.symm ▸ allowZ⟩,gu⟩
    have count : ((List.finRange m).filter a).length=(pairedGuestIndex P.queue allow y x z).length :=
      (List.length_map P.guest).symm.trans p.length_eq
    change scoreOf (B.jTerms P.guest (.legal y x z)) ω = _
    simp only [TerminalReadBank.jTerms,scoreOf,List.map_map,Function.comp_def,ReadBit.weightedProduct,
      List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,good.position,good.permission,observedJ]
    have F := sum_filter_as_ite (List.finRange m) a (fun _ => (1:Rat))
    simp only [a,decide_eq_true_eq] at F
    rw [←F,rat_sum_const,count,Rat.mul_one]
  | masks y i j =>
    let a : Fin v→Bool := fun z => decide (R.Adj y z ∧ allow (i,z)=true ∧ allow (j,z)=true)
    have nd : ((commonTags R allow y i j).map (fun e => e.arc.2)).Nodup :=
      nodup_key_of_injective_on _ _ ((incident_tags_nd R y).filter _)
        (fun hu hw e => unique_incident_tip (List.mem_filter.mp hu).1 (List.mem_filter.mp hw).1 e)
    have p : ((commonTags R allow y i j).map (fun e => e.arc.2)).Perm ((List.finRange v).filter a) := by
      apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange _).filter _)).mpr
      intro z
      simp only [List.mem_map,commonTags,List.mem_filter,Bool.and_eq_true_iff,List.mem_finRange,true_and,
        a,decide_eq_true_eq]
      constructor
      · rintro ⟨t,⟨ht,hi,hj⟩,rfl⟩
        exact ⟨neighbor_tag_exact.mpr ⟨t,ht,rfl⟩,hi,hj⟩
      · rintro ⟨adj,ai,aj⟩
        obtain ⟨t,ht,e⟩ := neighbor_tag_exact.mp adj
        exact ⟨t,⟨ht,e.symm ▸ ai,e.symm ▸ aj⟩,e⟩
    have count : ((List.finRange v).filter a).length=(commonTags R allow y i j).length :=
      p.length_eq.symm.trans (List.length_map _)
    simp only [TerminalReadBank.jTerms,scoreOf,List.map_map,Function.comp_def,ReadBit.weightedProduct,
      List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,good.physical,good.permission,observedJ]
    have F := sum_filter_as_ite (List.finRange v) a (fun _ => (1:Rat))
    simp only [a,decide_eq_true_eq] at F
    rw [←F,rat_sum_const,count,Rat.mul_one]
  | paths y x =>
    let a : Fin v→Bool := fun z => decide (R.Adj y z ∧ R.Adj x z)
    have q : (retainedNeighbors R y x).Perm ((List.finRange v).filter a) := by
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _)).mpr
      intro z
      change z∈retainedNeighbors R y x ↔ z∈((List.finRange v).filter a)
      rw [retained_neighbor_mem]
      simp only [List.mem_filter,List.mem_finRange,true_and,a,decide_eq_true_eq]
    simp only [TerminalReadBank.jTerms,scoreOf,List.map_map,Function.comp_def,ReadBit.weightedProduct,
      List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff,good.physical,observedJ]
    have F := sum_filter_as_ite (List.finRange v) a (fun _ => (1:Rat))
    simp only [a,decide_eq_true_eq] at F
    rw [←F,rat_sum_const,q.length_eq.symm,Rat.mul_one]

end BHPT.TerminalMoments
