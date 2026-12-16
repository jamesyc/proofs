module
public import ErdosPosa.Counting

@[expose] public section
namespace ErdosPosa

/-- Enumeration with multiplicities of independent uniform choices. -/
def assignments {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | L::Ls => L.flatMap (fun x => (assignments Ls).map (fun tail => x::tail))

def succeeds {A : Type} (x : List A) (i : Nat) (test : A → Bool) : Bool :=
  (x[i]?).any test

private theorem sum_const {A : Type} (xs : List A) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,ih]
    omega

private theorem sum_flat {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun a => ((f a).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem assignments_length_cons {A : Type} (L : List A) (Ls : List (List A)) :
    (assignments (L::Ls)).length = L.length*(assignments Ls).length := by
  simp only [assignments]
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul,ih]
    omega

theorem assignments_nonempty {A : Type} (Ls : List (List A))
    (nonempty : ∀ L ∈ Ls, 0 < L.length) : 0 < (assignments Ls).length := by
  induction Ls with
  | nil => simp [assignments]
  | cons L Ls ih =>
    rw [assignments_length_cons]
    exact Nat.mul_pos (nonempty L (by simp)) (ih (fun X hX => nonempty X (by simp [hX])))

def successCount {A : Type} (Ls : List (List A)) (i : Nat) (test : A → Bool) : Nat :=
  ((assignments Ls).map (fun a => (succeeds a i test).toNat)).sum

private theorem sum_mul_right {A : Type} (xs : List A) (f : A → Nat) (m : Nat) :
    (xs.map (fun x => f x*m)).sum = (xs.map f).sum*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

theorem successCount_first {A : Type} (L : List A) (Ls : List (List A)) (test : A → Bool) :
    successCount (L::Ls) 0 test =
      (L.map (fun v => (test v).toNat)).sum*(assignments Ls).length := by
  simp only [successCount,assignments,sum_flat,List.map_map,Function.comp_def,succeeds,
    List.getElem?_cons_zero,Option.any_some]
  simp only [sum_const,Nat.mul_comm _ ((test _).toNat)]
  rw [sum_mul_right]

theorem successCount_later {A : Type} (L : List A) (Ls : List (List A))
    (i : Nat) (test : A → Bool) :
    successCount (L::Ls) (i+1) test = L.length*successCount Ls i test := by
  simp only [successCount,assignments,sum_flat,List.map_map,Function.comp_def,succeeds,
    List.getElem?_cons_succ,sum_const]

/-- A single coordinate witness gives a fraction guarantee in the full
independent experiment, no matter how many other coordinates there are. -/
theorem coordinate_survives {A : Type} (pre : List (List A)) (L : List A)
    (post : List (List A)) (test : A → Bool) {p q : Nat}
    (pack : L.length ≤ q) (wins : p ≤ (L.map (fun a => (test a).toNat)).sum) :
    p*(assignments (pre ++ L::post)).length ≤ q*successCount (pre ++ L::post) pre.length test := by
  induction pre with
  | nil =>
    rw [List.nil_append,List.length_nil,assignments_length_cons,successCount_first,
      ←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm q]; exact Nat.mul_le_mul wins pack)
  | cons hd tl ih =>
    simp only [List.cons_append,List.length_cons,assignments_length_cons,successCount_later]
    exact (by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left hd.length ih)

theorem sum_monotone_here {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- The contraction averaging argument with one local witness for an edge's
survival. For the torso, each non-direct edge has a center with at most T
neighbors, including both endpoints. The other bound uses 4D' instead of T. -/
theorem independent_contraction_average {A E : Type} (Ls : List (List A))
    (nonempty : ∀ X ∈ Ls, 0 < X.length) (edges : List E)
    (retains : List A → E → Bool) {p q bound n : Nat} (hpq : p ≤ q)
    (witness : ∀ e ∈ edges,
      (∀ a ∈ assignments Ls, retains a e = true) ∨
      ∃ (pre : List (List A)) (L : List A) (post : List (List A)) (test : A → Bool),
        Ls = pre ++ L::post ∧ L.length ≤ q ∧
        p ≤ (L.map (fun a => (test a).toNat)).sum ∧
        ∀ a ∈ assignments Ls, succeeds a pre.length test = true → retains a e = true)
    (sparse : ∀ o ∈ assignments Ls,
      2*(edges.map (fun e => (retains o e).toNat)).sum ≤ bound*n) :
    2*p*edges.length ≤ q*bound*n := by
  apply count_surviving_degree (assignments Ls) edges (assignments_nonempty Ls nonempty)
    retains ?_ sparse
  intro e he
  rcases witness e he with hd | ⟨pre,L,post,test,hLs,hLen,hWins,himpl⟩
  · have hm := sum_monotone_here (assignments Ls) (fun _ => 1) (fun a => (retains a e).toNat)
      (fun a ha => by simp [hd a ha])
    rw [sum_const,Nat.mul_one] at hm
    exact Nat.mul_le_mul hpq hm
  · have hm : successCount Ls pre.length test ≤
        ((assignments Ls).map (fun a => (retains a e).toNat)).sum := by
      unfold successCount
      apply sum_monotone_here
      intro a ha
      cases h : succeeds a pre.length test with
      | false => simp
      | true => simp [himpl a ha h]
    exact Nat.le_trans (by simpa only [hLs] using coordinate_survives pre L post test hLen hWins)
      (Nat.mul_le_mul_left _ hm)

end ErdosPosa
