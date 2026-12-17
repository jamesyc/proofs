module
public import BHPT.PathCaseRawColumns
public import BHPT.PathCaseARemainder

@[expose] public section

/-! Convert raw protected counts to actual A/B counts using true
row/column edits and true graph differences. Positive and negative
slot requirements share the same deletion charge. -/

namespace BHPT.PathCase

variable {v g : Nat}

def vacancyBit (M : Fin g → Fin v → Bool) (i : Fin g × Bool) (x : Fin v) : Bool :=
  M i.1 x == i.2

def columnBit (M : Fin g → Fin v → Bool) (x : Fin v × Bool) (i : Fin g) : Bool :=
  M i x.1 == x.2

theorem label_prescription_edit {α : Type} (W : List α) (f g : α → Bool) (b : Bool) :
    edits W (fun x => f x == b) (fun x => g x == b) = edits W f g := by
  unfold edits
  apply congrArg (fun p : α → Bool => W.countP p)
  funext x
  cases hf : f x <;> cases hg : g x <;> cases b <;> simp only [hf,hg] <;> rfl

namespace RawStar
variable (C : RawStar v g)

noncomputable def actualMask (G : Graph v) (M : Fin g → Fin v → Bool) : Fin v → Bool :=
  condition ((C.centers.map (AdjBit G)) ++ (C.flags.map (vacancyBit M)))

theorem actualMask_spec (G : Graph v) (M : Fin g → Fin v → Bool) (x : Fin v) :
    C.actualMask G M x=true ↔ (∀ y∈C.centers,G.Adj y x) ∧ (∀ i∈C.flags,M i.1 x=i.2) := by
  simp only [actualMask,condition,List.all_append,Bool.and_eq_true_iff,List.all_map,
    Function.comp_def,List.all_eq_true,adjBit_true,vacancyBit,beq_iff_eq]

theorem rawMask_count (ω : RawAddress v g → Bool) :
    (List.finRange v).countP (C.actualMask (rawGraph ω) (rawAllowed ω)) = (C.hits ω).length := by
  rw [List.countP_eq_length_filter]
  have nd : (C.hits ω).Nodup := by
    apply List.pairwise_map.mpr
    have d : C.targets.attach.Nodup := by
      have q : (C.targets.attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact SmallCore.Hall.without_nodup (List.nodup_finRange _)
      exact (List.pairwise_map.mp q).imp fun n e => n (congrArg Subtype.val e)
    exact (d.filter _).imp (fun ne e => ne (Subtype.ext e))
  have e := (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).filter _) nd).mpr (fun x => by
    simp only [List.mem_filter,List.mem_finRange,true_and]
    exact (C.actualMask_spec (rawGraph ω) (rawAllowed ω) x).trans (C.mem_hits ω x).symm)
  exact e.length_eq

theorem actualMask_change (A B : Graph v) (M N : Fin g → Fin v → Bool)
    (r s : Nat)
    (edges : ∀ y∈C.centers,edgeIncidence y (Remove A B)+edgeIncidence y (Remove B A)≤r)
    (slots : ∀ i∈C.flags,edits (List.finRange v) (M i.1) (N i.1)≤s) :
    let D := C.centers.length*r+C.flags.length*s
    let X := (List.finRange v).countP (C.actualMask A M)
    let Y := (List.finRange v).countP (C.actualMask B N)
    X≤Y+D ∧ Y≤X+D := by
  let T :=
    (C.centers.map (fun y => (AdjBit A y,AdjBit B y))) ++
      (C.flags.map (fun i => (vacancyBit M i,vacancyBit N i)))
  have e1 : condition (T.map Prod.fst) = C.actualMask A M := by
    simp only [T,actualMask,List.map_append,List.map_map,Function.comp_def]
  have e2 : condition (T.map Prod.snd) = C.actualMask B N := by
    simp only [T,actualMask,List.map_append,List.map_map,Function.comp_def]
  have bound {α : Type} (W : List α) (f : α→Nat) (n : Nat) (h : ∀ x∈W,f x≤n) :
    (W.map f).sum≤W.length*n := by
    induction W with
    | nil => simp
    | cons a W ih =>
      have b := h a (by simp)
      have z := ih (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have d : (T.map (fun t => edits (List.finRange v) t.1 t.2)).sum ≤
    C.centers.length*r+C.flags.length*s := by
    simp only [T,List.map_append,List.sum_append,List.map_map,Function.comp_def]
    refine Nat.add_le_add (bound _ _ _ ?_) (bound _ _ _ ?_)
    · intro y hy
      exact Nat.le_trans (adjacent_edit_bound A B y _ (List.nodup_finRange _)) (edges y hy)
    · intro i hi
      exact Nat.le_trans (Nat.le_of_eq (label_prescription_edit _ _ _ i.2)) (slots i hi)
  have h := pattern_change (List.finRange v) T
  dsimp only at h ⊢
  rw [e1,e2] at h
  omega

/-- Exact raw-count to actual-count A1 transfer. In particular this
applies to B.v by taking the measured bound on real parity payments
in the physical term and keeping the same path guest masks. -/
theorem actualA1_from_raw (ω : RawAddress v g → Bool) (G : Graph v) (M : Fin g → Fin v → Bool)
    (r s : Nat)
    (edges : ∀ y∈C.centers,edgeIncidence y (Remove (rawGraph ω) G)+
      edgeIncidence y (Remove G (rawGraph ω))≤r)
    (slots : ∀ i∈C.flags,edits (List.finRange v) (rawAllowed ω i.1) (M i.1)≤s) :
    let D := C.centers.length*r+C.flags.length*s
    let X := (C.hits ω).length
    let Y := (List.finRange v).countP (C.actualMask G M)
    X≤Y+D ∧ Y≤X+D := by
  have h := C.actualMask_change (rawGraph ω) G (rawAllowed ω) M r s edges slots
  dsimp only at h ⊢
  rwa [C.rawMask_count] at h

end RawStar

namespace RawColumn
variable (C : RawColumn v g)

def actualMask (M : Fin g → Fin v → Bool) : Fin g → Bool :=
  condition (C.flags.map (columnBit M))

theorem actualMask_spec (M : Fin g → Fin v → Bool) (i : Fin g) :
    C.actualMask M i=true ↔ (∀ p∈C.flags,M i p.1=p.2) := by
  simp only [actualMask,condition,List.all_map,Function.comp_def,
    List.all_eq_true,columnBit,beq_iff_eq]

theorem rawMask_count (ω : RawAddress v g → Bool) :
    C.rows.countP (C.actualMask (rawAllowed ω)) = (C.hits ω).length := by
  rw [List.countP_eq_length_filter]
  have nd1 : (C.rows.filter (C.actualMask (rawAllowed ω))).Nodup := C.rowsDistinct.filter _
  have nd2 : (C.hits ω).Nodup := C.rowsDistinct.filter _
  have e := (List.perm_ext_iff_of_nodup nd1 nd2).mpr (fun i => by
    rw [List.mem_filter,C.mem_hits]
    exact and_congr Iff.rfl (C.actualMask_spec (rawAllowed ω) i))
  exact e.length_eq

theorem actualA2_from_raw (ω : RawAddress v g → Bool) (M : Fin g → Fin v → Bool) (s : Nat)
    (columnBound : ∀ p∈C.flags,
      edits C.rows (fun i => rawAllowed ω i p.1) (fun i => M i p.1) ≤ s) :
    let D := C.flags.length*s
    let X := (C.hits ω).length
    let Y := C.rows.countP (C.actualMask M)
    X≤Y+D ∧ Y≤X+D := by
  let T := C.flags.map (fun p => (columnBit (rawAllowed ω) p,columnBit M p))
  have e1 : condition (T.map Prod.fst) = C.actualMask (rawAllowed ω) := by
    simp only [T, actualMask,List.map_map,Function.comp_def]
  have e2 : condition (T.map Prod.snd) = C.actualMask M := by
    simp only [T, actualMask,List.map_map,Function.comp_def]
  have bound (W : List (Fin v × Bool)) (h : ∀ x∈W,
      edits C.rows (columnBit (rawAllowed ω) x) (columnBit M x) ≤ s) :
      (W.map (fun x => edits C.rows (columnBit (rawAllowed ω) x) (columnBit M x))).sum ≤ W.length*s := by
    induction W with
    | nil => simp
    | cons a W ih =>
      have b := h a (by simp)
      have z := ih (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have d : (T.map (fun p => edits C.rows p.1 p.2)).sum ≤ C.flags.length*s := by
    simp only [T,List.map_map,Function.comp_def]
    apply bound
    intro x hx
    exact Nat.le_trans (Nat.le_of_eq (label_prescription_edit _ _ _ x.2)) (columnBound x hx)
  have h := pattern_change C.rows T
  dsimp only at h ⊢
  rw [e1,e2,C.rawMask_count] at h
  omega

end RawColumn
end BHPT.PathCase
