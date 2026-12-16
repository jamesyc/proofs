module
public import Std

@[expose] public section
namespace ErdosPosa

private theorem sum_bounds {A : Type} (L : List A) (f : A → Nat) {n : Nat}
    (h : ∀ x ∈ L, f x ≤ n) : (L.map f).sum ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h₁ := h a (List.mem_cons_self ..)
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_lower_bounds {A : Type} (L : List A) (f : A → Nat) {n : Nat}
    (h : ∀ x ∈ L, n ≤ f x) : L.length*n ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h₁ := h a (List.mem_cons_self ..)
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_mul_left {A : Type} (L : List A) (f : A → Nat) (c : Nat) :
    (L.map (fun a => c*(f a))).sum = c*(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_add_functions {A : Type} (L : List A) (f g : A → Nat) :
    (L.map (fun a => f a+g a)).sum = (L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem double_count {A B : Type} (L : List A) (M : List B) (f : A → B → Nat) :
    (L.map (fun a => (M.map (f a)).sum)).sum =
      (M.map (fun b => (L.map (fun a => f a b)).sum)).sum := by
  induction L with
  | nil =>
    induction M with
    | nil => rfl
    | cons b m ih =>
      simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add] at *
      exact ih
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih, sum_add_functions]

/-- The exact finite averaging step behind the torso and auxiliary-graph
bounds in §4.2. The list of outcomes represents a uniform experiment
(repetitions can encode weights). Each candidate edge appears in at least
p/q of the outcomes and each outcome contains at most d edges. -/
theorem count_surviving_edges {O E : Type} (outcomes : List O) (edges : List E)
    (nonempty : 0 < outcomes.length) (kept : O → E → Bool)
    {p q d : Nat}
    (survival : ∀ e ∈ edges,
      p*outcomes.length ≤ q*(outcomes.map (fun o => (kept o e).toNat)).sum)
    (sparse : ∀ o ∈ outcomes, (edges.map (fun e => (kept o e).toNat)).sum ≤ d) :
    p*edges.length ≤ q*d := by
  let f := fun (o : O) (e : E) => (kept o e).toNat
  have a := sum_lower_bounds edges (fun e => q*(outcomes.map (fun o => f o e)).sum) survival
  rw [sum_mul_left] at a
  have b := sum_bounds outcomes (fun o => (edges.map (f o)).sum) sparse
  have h := Nat.le_trans a (Nat.mul_le_mul_left q (by
    rw [← double_count outcomes edges f]
    exact b))
  have hh : outcomes.length*(p*edges.length) ≤ outcomes.length*(q*d) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  exact Nat.le_of_mul_le_mul_left hh nonempty

/-- Ordered pairs of graphs give a factor of two in the average degree. In
particular, p=2 gives 4 times the torso edge count on the left side. -/
theorem count_surviving_degree {O E : Type} (outcomes : List O) (edges : List E)
    (nonempty : 0 < outcomes.length) (kept : O → E → Bool)
    {p q bound n : Nat}
    (survival : ∀ e ∈ edges,
      p*outcomes.length ≤ q*(outcomes.map (fun o => (kept o e).toNat)).sum)
    (sparse : ∀ o ∈ outcomes, 2*(edges.map (fun e => (kept o e).toNat)).sum ≤ bound*n) :
    2*p*edges.length ≤ q*bound*n := by
  let f := fun (o : O) (e : E) => (kept o e).toNat
  have a := sum_lower_bounds edges (fun e => q*(outcomes.map (fun o => f o e)).sum) survival
  rw [sum_mul_left] at a
  have b := sum_bounds outcomes (fun o => 2*(edges.map (f o)).sum) sparse
  rw [sum_mul_left, double_count outcomes edges f] at b
  have hh : outcomes.length*(2*p*edges.length) ≤ outcomes.length*(q*bound*n) := by
    have h₁ := Nat.mul_le_mul_left 2 a
    have h₂ := Nat.mul_le_mul_left q b
    have mid' (x : Nat) : 2*(q*x) = q*(2*x) := by ac_rfl
    rw [mid'] at h₁
    exact Nat.le_trans
      (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h₁)
      (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h₂)
  exact Nat.le_of_mul_le_mul_left hh nonempty

end ErdosPosa
