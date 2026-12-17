module
public import BHPT.PathCaseFOrdinary

@[expose] public section

/-! Exact correction-prefix counters. The forced table names two
interior sites per correction. Every other interior site charges
the free counter and never the already existing original anchors. -/

namespace BHPT.PathCase.FProgram.Prefix
open SmallCore
variable {v g t : Nat} {J : FProgram v g t} {G : Graph v}

noncomputable def newUses (P : J.Prefix G) (x : Fin v) : Nat :=
  (P.paid.countP fun a => @decide _ (Classical.propDecidable (a.trace.interior x)))

def forcedUses (M : List (Fin v×Fin v)) (x : Fin v) : Nat := endIncidence x M

noncomputable def freeUses (P : J.Prefix G) (M : List (Fin v×Fin v)) (x : Fin v) : Nat :=
  P.newUses x-forcedUses M x

noncomputable def saturated (P : J.Prefix G) (M : List (Fin v×Fin v)) (cap : Nat) : List (Fin v) :=
  (List.finRange v).filter fun x => decide (cap≤P.freeUses M x)

noncomputable def blocked (P : J.Prefix G) (u w : Fin v) : List (Fin g) := by
  classical
  exact (P.paid.filter fun a => decide (a.trace.interior u ∨ a.trace.interior w)).map fun a => J.guest a.id

private theorem count_or_le {α : Type} (W : List α) (p q : α→Bool) :
    W.countP (fun a => p a||q a)≤W.countP p+W.countP q := by
  induction W with
  | nil => simp
  | cons a W ih =>
    cases h : p a <;> cases k : q a <;> simp [h,k] <;> omega

theorem blocked_size (P : J.Prefix G) (u w : Fin v) :
    (P.blocked u w).length≤P.newUses u+P.newUses w := by
  classical
  unfold blocked newUses
  rw [List.length_map,←List.countP_eq_length_filter]
  have e : (fun a : J.Entry G => decide (a.trace.interior u ∨ a.trace.interior w)) =
    (fun a => @decide _ (Classical.propDecidable (a.trace.interior u)) ||
      @decide _ (Classical.propDecidable (a.trace.interior w))) := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [e]
  exact count_or_le _ _ _

theorem not_in_guest_ban (P : J.Prefix G) (u w : Fin v) (a : Fin g)
    (outside : a∉P.blocked u w) (U : J.free a u=true) (W : J.free a w=true) :
    u∉P.banned a ∧ w∉P.banned a := by
  classical
  have F (x : Fin v) (xuw : x=u∨x=w) (xf : J.free a x=true) : x∉P.banned a := by
    intro hx
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
    have g := beq_iff_eq.mp (List.mem_filter.mp hr).2
    have p := r.trace.visits_cases x ((r.visits_sites J x).mpr hx)
    have n : r.trace.interior x := by
      rcases p with s|s|s
      · have z := J.ends_occupied r.id x (r.anchor_mem J x (.inl s))
        rw [g,xf] at z
        exact False.elim (Bool.noConfusion z)
      · have z := J.ends_occupied r.id x (r.anchor_mem J x (.inr s))
        rw [g,xf] at z
        exact False.elim (Bool.noConfusion z)
      · exact s
    apply outside
    refine List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨(List.mem_filter.mp hr).1,?_⟩,g⟩
    apply decide_eq_true
    rcases xuw with rfl|rfl
    · exact .inl n
    · exact .inr n
  exact ⟨F u (.inl rfl) U,F w (.inr rfl) W⟩

private theorem sum_nat_mono (L : List α) (a b : α→Nat) (h : ∀ x∈L,a x≤b x) :
    (L.map a).sum≤(L.map b).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem sums_swap (A : List α) (B : List β) (f : α→β→Nat) :
    (A.map (fun a => (B.map (f a)).sum)).sum=
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil =>
    induction B with
    | nil => rfl
    | cons b B ih =>
      have e : (B.map (fun _ => (0:Nat))).sum=0 := ih.symm
      simp [e]
  | cons a A ih =>
    have add (L : List β) (g h : β→Nat) :
        (L.map fun q => g q+h q).sum=(L.map g).sum+(L.map h).sum := by
      induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        omega
    simp only [List.map_cons,List.sum_cons,add,ih]

private theorem count_is_sum (A : List α) (p : α→Bool) :
    A.countP p=(A.map fun x => if p x then 1 else 0).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => cases h : p a <;> simp [h,ih,Nat.add_comm]

private theorem visits_count_le (a : J.Entry G) :
    (List.finRange v).countP (fun x => a.trace.visits x)≤12 := by
  rw [List.countP_eq_length_filter]
  have nd : ((List.finRange v).filter a.trace.visits).Nodup := (List.nodup_finRange _).filter _
  have sub : (List.finRange v).filter a.trace.visits⊆a.sites J :=
    fun x hx => (a.visits_sites J x).mp (List.mem_filter.mp hx).2
  exact Nat.le_trans (nd.length_le_of_subset sub) (by simp [Entry.sites])

private theorem total_used_cap (P : J.Prefix G) :
    ((List.finRange v).map P.newUses).sum≤12*P.paid.length := by
  classical
  let f (x : Fin v) (a : J.Entry G) := if a.trace.interior x then 1 else 0
  have h₁ : ((List.finRange v).map P.newUses).sum =
      ((List.finRange v).map (fun x => (P.paid.map (f x)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    unfold newUses
    rw [count_is_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simp [f]
  rw [h₁,sums_swap]
  have e : ∀ a∈P.paid,((List.finRange v).map (fun x => f x a)).sum≤12 := by
    intro a _
    have h := visits_count_le a
    rw [count_is_sum] at h
    refine Nat.le_trans (sum_nat_mono _ _ _ ?_) h
    intro x _
    by_cases y : a.trace.interior x
    · obtain ⟨i,lo,hi,e⟩ := y
      have no : a.trace.visits x=true := (a.trace.visits_iff x).mpr ⟨i,e⟩
      exact (show f x a ≤ _ by simp [f,no,show a.trace.interior x from ⟨i,lo,hi,e⟩])
    · simp [f,y]
  have h := sum_nat_mono P.paid _ _ e
  have const (W : List (J.Entry G)) : (W.map (fun _ => (12:Nat))).sum=12*W.length := by
    induction W with
    | nil => rfl
    | cons a W ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  rwa [const] at h

theorem saturated_size (P : J.Prefix G) (M : List (Fin v×Fin v)) (cap bound total : Nat)
    (gross : P.paid.length≤total) (enough : 12*total<(bound+1)*cap) :
    (P.saturated M cap).length≤bound := by
  unfold saturated
  apply FSelection.saturation_budget _ _ cap bound (12*total) _ enough
  refine Nat.le_trans (sum_nat_mono _ _ P.newUses (fun x _ => Nat.sub_le ..))
    (Nat.le_trans P.total_used_cap (Nat.mul_le_mul_left _ gross))

end BHPT.PathCase.FProgram.Prefix
