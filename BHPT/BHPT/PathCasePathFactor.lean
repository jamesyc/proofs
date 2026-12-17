module
public import BHPT.PathCasePathEnumerate

@[expose] public section

/-! Exactly which density factors disappear when some positions
are already fixed? They are the newly fully frozen edges. -/

namespace BHPT.PathCase.PathEnumeration
open BHPT.Coins

variable {u : Nat} (F : Graph u)

def ended (P : List (Fin u)) (e : Edge u) : Bool := decide (e.low∈P ∧ e.high∈P)

def exposed (A P : List (Fin u)) : List (Edge u) :=
  F.edges.filter fun e => ended (A++P) e && !(ended P e)

theorem ended_mono {P Q : List (Fin u)} (h : P⊆Q) (e : Edge u) :
    ended P e=true → ended Q e=true := by
  simp only [ended,decide_eq_true_eq]
  exact fun a => ⟨h a.1,h a.2⟩

theorem ended_order (a : Fin u) (A P : List (Fin u)) (e : Edge u) :
    ended (A++a::P) e=ended ((a::A)++P) e := by
  simp only [ended,List.mem_append,List.mem_cons,List.cons_append]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  grind

private theorem filter_partition {α : Type} (V : List α) (f g h : α→Bool)
    (cover : ∀ x∈V,h x=true ↔ f x=true ∨ g x=true)
    (apart : ∀ x∈V,f x=true → g x=false) :
    (V.filter f++V.filter g).Perm (V.filter h) := by
  induction V with
  | nil => simp
  | cons x V ih =>
    have p := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
      (fun y hy => apart y (List.mem_cons_of_mem _ hy))
    have c := cover x (by simp)
    have d := apart x (by simp)
    cases hf : f x <;> cases hg : g x
    · have hx : h x=false := by cases e : h x <;> simp_all
      simpa [List.filter_cons,hf,hg,hx] using p
    · have hx : h x=true := c.mpr (Or.inr hg)
      have r := (List.perm_middle (a := x) (l₁ := V.filter f) (l₂ := V.filter g))
      simpa [List.filter_cons,hf,hg,hx] using r.trans (p.cons x)
    · have hx : h x=true := c.mpr (Or.inl hf)
      simpa [List.filter_cons,hf,hg,hx] using p.cons x
    · exact False.elim (by have h := d hf; simp [hg] at h)

theorem exposed_step (a : Fin u) (A P : List (Fin u)) :
    (exposed F [a] P++exposed F A (a::P)).Perm (exposed F (a::A) P) := by
  unfold exposed
  apply filter_partition
  · intro e _
    have old := ended_mono (P:=P) (Q:=a::P) (fun _ h => List.mem_cons_of_mem _ h) e
    have later := ended_mono (P:=a::P) (Q:=A++a::P)
      (fun _ h => List.mem_append_right _ h) e
    rw [ended_order a A P e] at later ⊢
    cases a0 : ended P e <;> cases a1 : ended (a::P) e <;>
      cases a2 : ended ((a::A)++P) e <;> simp_all
  · intro e _ h
    have q := (Bool.and_eq_true_iff.mp h).1
    simp only [List.singleton_append] at q
    simp [q]

def price (w : Fin u→Rat) (d : Edge u→Rat) (a : Fin u) (P : List (Fin u)) : Rat :=
  w a * ((exposed F [a] P).map d).prod

theorem model_edges (w : Fin u→Rat) (d : Edge u→Rat) (A P : List (Fin u)) :
    model (price F w d) A P =
      (A.map w).prod*((exposed F A P).map d).prod := by
  induction A generalizing P with
  | nil =>
    have e : exposed F [] P=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x h
      have b := (List.mem_filter.mp h).2
      change (ended P x && !ended P x)=true at b
      cases h : ended P x <;> simp [h] at b
    simp [model,e]
  | cons a A ih =>
    simp only [model,price,ih,List.map_cons,List.prod_cons]
    rw [←prod_map_perm (exposed_step F a A P) d,prod_map_append]
    grind

/-- Unfinished edges partition into those forced by B and those left afterward. -/
theorem expose_forced (A B P : List (Fin u)) :
    (exposed F B P++exposed F A (B++P)).Perm (exposed F (A++B) P) := by
  unfold exposed
  apply filter_partition
  · intro e _
    have old := ended_mono (P:=P) (Q:=B++P) (fun _ h => List.mem_append_right _ h) e
    have later := ended_mono (P:=B++P) (Q:=A++(B++P))
      (fun _ h => List.mem_append_right _ h) e
    rw [List.append_assoc]
    cases a0 : ended P e <;> cases a1 : ended (B++P) e <;>
      cases a2 : ended (A++(B++P)) e <;> simp_all
  · intro e _ h
    have q := (Bool.and_eq_true_iff.mp h).1
    simp [q]

/-- The denominator of the ideal projection is precisely one free-pool
size per newly specified role and one density per newly forced edge. -/
theorem model_factor (w : Fin u→Rat) (d : Edge u→Rat) (A B P : List (Fin u)) :
    model (price F w d) (A++B) P =
      model (price F w d) A (B++P) *
        ((B.map w).prod*((exposed F B P).map d).prod) := by
  rw [model_edges,model_edges,prod_map_append,
    ←prod_map_perm (expose_forced F A B P) d,prod_map_append]
  grind

theorem model_factor_perm (w : Fin u→Rat) (d : Edge u→Rat) {A A' : List (Fin u)}
    (P : List (Fin u)) (h : A.Perm A') :
    model (price F w d) A P = model (price F w d) A' P := by
  rw [model_edges,model_edges,prod_map_perm h w]
  have e : exposed F A P=exposed F A' P := by
    unfold exposed
    apply List.filter_congr
    intro e _
    have k : ended (A++P) e=ended (A'++P) e := by
      apply Bool.eq_iff_iff.mpr
      simp only [ended,decide_eq_true_eq]
      exact and_congr ((h.append_right P).mem_iff) ((h.append_right P).mem_iff)
    simp [k]
  rw [e]

end BHPT.PathCase.PathEnumeration
