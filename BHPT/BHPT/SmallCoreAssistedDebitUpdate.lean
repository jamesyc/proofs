module
public import BHPT.SmallCoreAssistedChronology

@[expose] public section

namespace BHPT.SmallCore.Assisted

theorem debit_targets_nodup {E : List (Edge w)} (nd : E.Nodup) (a : Fin w) :
    (debitTargets E a).Nodup := by
  unfold debitTargets
  apply List.pairwise_map.mpr
  have filt := nd.filter (fun e => decide (a=e.low ∨ a=e.high))
  apply filt.imp_of_mem
  intro e f em fm ne name
  have ea : a=e.low ∨ a=e.high := of_decide_eq_true (List.mem_filter.mp em).2
  have fa : a=f.low ∨ a=f.high := of_decide_eq_true (List.mem_filter.mp fm).2
  apply ne
  apply Subtype.ext
  calc
    e.val=(Edge.ofDistinct a (other a e) (other_ne a e ea)).val :=
      congrArg Subtype.val (other_recovers a e ea).symm
    _=Orientation.name (a,other a e) := Leaf.name_ofDistinct _
    _=Orientation.name (a,other a f) := by rw [name]
    _=(Edge.ofDistinct a (other a f) (other_ne a f fa)).val := (Leaf.name_ofDistinct _).symm
    _=f.val := congrArg Subtype.val (other_recovers a f fa)

theorem actual_debit_contact {G : Graph v} {A : Graph w} {live : List (Fin v)}
    (P : PartialEmbedding G A live) (owner : Edge v→Bool) {Q : List (Fin w)} {x y : Fin w}
    (paid : y∈targetsInto (P.payment owner) Q x) :
    (∃ u∈live,∃ v∈live,P.image u=x ∧ P.image v=y ∧ G.Adj u v) ∧ y∈Q := by
  obtain ⟨hit,yQ⟩ := List.mem_filter.mp paid
  obtain ⟨e,em,atY⟩ := List.mem_map.mp hit
  have xE : x=Edge.low e ∨ x=Edge.high e := of_decide_eq_true (List.mem_filter.mp em).2
  have eq : e.val=Orientation.name (x,y) := by
    calc
      e.val=(Edge.ofDistinct x (other x e) (other_ne x e xE)).val :=
        congrArg Subtype.val (other_recovers x e xE).symm
      _=Orientation.name (x,other x e) := Leaf.name_ofDistinct _
      _=Orientation.name (x,y) := by rw [atY]
  exact ⟨P.payment_contact owner (List.mem_map.mpr ⟨e,(List.mem_filter.mp em).1,eq⟩),
    of_decide_eq_true yQ⟩

/-- One guest adds at most one old incidence per actually placed Q
site at a donor. Distinct original leaves are not assumed: the
receipt uses the actual injective core map by construction. -/
theorem per_guest_contact_bump {G : Graph v} {A : Graph w} {live : List (Fin v)}
    (P : PartialEmbedding G A live) (owner : Edge v→Bool)
    (Q : List (Fin w)) (bound : Nat)
    (fits : ((live.map P.image).filter (fun y => decide (y∈Q))).length≤bound) (x : Fin w) :
    (targetsInto (P.payment owner) Q x).length≤bound := by
  let R := targetsInto (P.payment owner) Q x
  have nd : R.Nodup := (debit_targets_nodup (P.payment_nodup owner) x).filter _
  have sub : R⊆(live.map P.image).filter (fun y => decide (y∈Q)) := by
    intro y ym
    obtain ⟨⟨_,_,v,vm,_,e,_⟩,yQ⟩ := actual_debit_contact P owner ym
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,vm,e⟩,decide_eq_true yQ⟩
  exact Nat.le_trans (nd.length_le_of_subset sub) fits

/-- Pay the true original core edges of this guest. A donor whose
earlier Q load was at threshold was not an admissible image; a donor
not used by this guest carries no new bill. -/
theorem replay_paid_donor_caps {G : Graph v} {H : Graph w} {live : List (Fin v)}
    (prior : List (Edge w)) (P : PartialEmbedding G (debitForest H prior) live)
    (owner : Edge v→Bool) (Q W : List (Fin w)) (threshold bump : Nat)
    (priorBound : ∀ x∈W,(targetsInto prior Q x).length≤threshold+bump)
    (avoidBusy : ∀ u∈live,P.image u∈W→
      P.image u∉busyForest (incidenceRows prior Q) threshold)
    (cap : ((live.map P.image).filter (fun y => decide (y∈Q))).length≤bump) :
    ∀ x∈W,(targetsInto (prior++P.payment owner) Q x).length≤threshold+bump := by
  intro x xW
  rw [target_into_append,List.length_append]
  have oldcap := priorBound x xW
  let R := targetsInto (P.payment owner) Q x
  have nd : R.Nodup := (debit_targets_nodup (P.payment_nodup owner) x).filter _
  have sub : R⊆(live.map P.image).filter (fun y => decide (y∈Q)) := by
    intro y ym
    obtain ⟨⟨_,_,v,vm,_,e,_⟩,yQ⟩ := actual_debit_contact P owner ym
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,vm,e⟩,decide_eq_true yQ⟩
  have adds := Nat.le_trans (nd.length_le_of_subset sub) cap
  change R.length≤bump at adds
  change (targetsInto prior Q x).length+R.length≤_
  by_cases empty : R=[]
  · simp [empty,oldcap]
  · obtain ⟨y,ym⟩ := List.exists_mem_of_ne_nil R empty
    obtain ⟨⟨u,um,_,_,eq,_,_⟩,_⟩ := actual_debit_contact P owner ym
    have free : x∉busyForest (incidenceRows prior Q) threshold :=
      eq ▸ avoidBusy u um (eq.symm ▸ xW)
    have lt : (targetsInto prior Q x).length<threshold := by
      apply Nat.lt_of_not_ge
      intro g
      apply free
      refine List.mem_filter.mpr ⟨List.mem_finRange x,decide_eq_true ?_⟩
      rw [incidence_into prior Q x]
      exact g
    omega

end BHPT.SmallCore.Assisted
