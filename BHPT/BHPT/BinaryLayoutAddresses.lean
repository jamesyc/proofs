module
public import BHPT.BinaryInitialSampling
public import BHPT.BinaryTicketBounds

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

abbrev EdgeTag (v : Nat) := Edge v×Bool

def EdgeTag.arc (t : EdgeTag v) : Directed v := directed t.1 t.2

def EdgeTag.flip (t : EdgeTag v) : EdgeTag v := (t.1,!t.2)

theorem EdgeTag.arc_flip (e : EdgeTag v) : e.flip.arc=e.arc.swap := by
  obtain ⟨e,b⟩ := e
  cases b <;> rfl

theorem EdgeTag.arc_inj {e f : EdgeTag v} (h : e.arc=f.arc) : e=f := by
  have name := congrArg Orientation.name h
  have val : e.1.val=f.1.val := by simpa only [EdgeTag.arc,directed_names] using name
  have first : e.1=f.1 := Subtype.ext val
  obtain ⟨e,b⟩ := e
  obtain ⟨f,c⟩ := f
  change e=f at first
  subst f
  cases b <;> cases c
  · rfl
  · exact False.elim (e.low_ne_high (congrArg Prod.fst h).symm)
  · exact False.elim (e.low_ne_high (congrArg Prod.fst h))
  · rfl

def incidentTags (R : Graph v) (y : Fin v) : List (EdgeTag v) :=
  (R.edges.filter (fun e => decide (e.low=y∨e.high=y))).map (fun e => (e,decide (e.low=y)))

theorem incident_tag_tail {R : Graph v} {y : Fin v} {t : EdgeTag v}
    (h : t∈incidentTags R y) : t.arc.1=y := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  have h' : e.low=y ∨ e.high=y := of_decide_eq_true (List.mem_filter.mp he).2
  rcases h' with hl|hh
  · simp [EdgeTag.arc,directed,hl]
  · have no : e.low≠y := fun k => e.low_ne_high (k.trans hh.symm)
    simp [EdgeTag.arc,directed,no,hh]

theorem incident_tag_edge {R : Graph v} {y : Fin v} {t : EdgeTag v}
    (h : t∈incidentTags R y) : t.1∈R.edges := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  exact (List.mem_filter.mp he).1

theorem incident_tag_backward (R : Graph v) (y : Fin v) (t : EdgeTag v)
    (he : t.1∈R.edges) (hy : t.arc.1=y) : t∈incidentTags R y := by
  obtain ⟨e,b⟩ := t
  apply List.mem_map.mpr
  refine ⟨e,?_,?_⟩
  · apply List.mem_filter.mpr
    refine ⟨he,decide_eq_true ?_⟩
    cases b
    · exact .inr hy
    · exact .inl hy
  · refine Prod.ext (by rfl) ?_
    cases b
    · have high : e.high=y := hy
      have low : e.low≠y := fun k => e.low_ne_high (k.trans high.symm)
      exact decide_eq_false low
    · have low : e.low=y := hy
      exact decide_eq_true low

theorem incident_tags_nd (R : Graph v) (y : Fin v) : (incidentTags R y).Nodup :=
  nodup_key_of_injective_on _ _ (R.nodup.filter _) (fun _ _ h => congrArg Prod.fst h)

theorem unique_incident_tip {R : Graph v} {y : Fin v} {t u : EdgeTag v}
    (ht : t∈incidentTags R y) (hu : u∈incidentTags R y) (tip : t.arc.2=u.arc.2) :
    t=u := EdgeTag.arc_inj (Prod.ext ((incident_tag_tail ht).trans (incident_tag_tail hu).symm) tip)

theorem incident_tip_nodup (R : Graph v) (y : Fin v) :
    ((incidentTags R y).map (fun e => e.arc.2)).Nodup :=
  nodup_key_of_injective_on _ _ (incident_tags_nd R y) unique_incident_tip

theorem incident_tag_bound (R : Graph v) (y : Fin v) : (incidentTags R y).length≤v := by
  have h := (incident_tip_nodup R y).length_le_of_subset (l₂ := List.finRange v)
    (by intro a _; exact List.mem_finRange a)
  simpa only [List.length_map,List.length_finRange] using h

theorem neighbor_tag_exact {R : Graph v} {y z : Fin v} :
    R.Adj y z ↔ ∃ e∈incidentTags R y,e.arc.2=z := by
  constructor
  · rintro ⟨e,he,⟨hy,hz⟩|⟨hy,hz⟩⟩
    · exact ⟨(e,true),incident_tag_backward R y _ he hy.symm,hz.symm⟩
    · exact ⟨(e,false),incident_tag_backward R y _ he hy.symm,hz.symm⟩
  · rintro ⟨⟨e,b⟩,he,eq⟩
    have ey := (incident_tag_tail he).symm
    refine ⟨e,incident_tag_edge he,?_⟩
    cases b
    · exact .inr ⟨ey,eq.symm⟩
    · exact .inl ⟨ey,eq.symm⟩

def allSlots (v g : Nat) : List (Fin g×Fin v) :=
  (List.finRange g).flatMap (fun i => (List.finRange v).map (fun x => (i,x)))

theorem mem_allSlots (t : Fin g×Fin v) : t∈allSlots v g :=
  List.mem_flatMap.mpr ⟨t.1,List.mem_finRange _,List.mem_map.mpr ⟨t.2,List.mem_finRange _,Prod.eta _⟩⟩

theorem allSlots_nd (v g : Nat) : (allSlots v g).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => nodup_key_of_injective_on _ _ (List.nodup_finRange v)
      (fun _ _ h => congrArg Prod.snd h),?_⟩
  exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq))

theorem slot_length (v g : Nat) : (allSlots v g).length=g*v := by
  rw [allSlots,List.length_flatMap]
  simp only [List.length_map,DegreeLedger.sum_map_const,List.length_finRange,Nat.mul_comm]

def allAddresses (R : Graph v) (g : Nat) : List (Address v g) :=
  R.edges.map Sum.inl ++ (allSlots v g).map Sum.inr

theorem allAddr_edge {R : Graph v} {e : Edge v} (he : e∈R.edges) :
    (Sum.inl e : Address v g)∈allAddresses R g :=
  List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)

theorem allAddr_slot (R : Graph v) (x : Fin g×Fin v) :
    (Sum.inr x : Address v g)∈allAddresses R g :=
  List.mem_append_right _ (List.mem_map.mpr ⟨x,mem_allSlots x,rfl⟩)

theorem allAddr_nd (R : Graph v) (g : Nat) : (allAddresses R g).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨nodup_key_of_injective_on _ _ R.nodup (fun _ _ h => Sum.inl.inj h),
    nodup_key_of_injective_on _ _ (allSlots_nd v g) (fun _ _ h => Sum.inr.inj h),?_⟩
  intro x hx y hy h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  cases h

theorem allAddr_budget (R : Graph v) (g : Nat) (gs : g≤2*v) :
    (allAddresses R g).length≤3*v^2 := by
  have h := injective_image_le R.edges (List.finRange (v*v))
    (fun e => pairCode e.low e.high) R.nodup (fun _ _ eq => Subtype.ext (Prod.ext
      (pairCode_inj eq).1 (pairCode_inj eq).2)) (fun _ _ => List.mem_finRange _)
  have h' : R.edges.length≤v*v := by simpa only [List.length_finRange] using h
  have gh := Nat.mul_le_mul_right v gs
  simp only [allAddresses,List.length_append,List.length_map,slot_length]
  have a : (2*v)*v=2*(v*v) := Nat.mul_assoc ..
  rw [a] at gh
  rw [Nat.pow_two]
  omega

end BHPT.TerminalMoments
