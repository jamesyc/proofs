module
public import BHPT.PathChestLoss

@[expose] public section

/-! Concrete links of an untrimmed role network and elementary
rectangle bounds. The row and column types need not coincide. -/

namespace BHPT.PathCase
open SmallCore
namespace Rect
variable {α β : Type}

def links (M : α → β → Bool) (X : List α) (Y : List β) : List (α × β) :=
  X.flatMap (fun x => (Y.filter (M x)).map (Prod.mk x))

@[simp] theorem mem_links {M : α → β → Bool} {X : List α} {Y : List β}
    {u : α × β} : u ∈ links M X Y ↔ u.1 ∈ X ∧ u.2 ∈ Y ∧ M u.1 u.2 := by
  cases u
  simp [links]

theorem nodup (M : α → β → Bool) {X : List α} {Y : List β}
    (xn : X.Nodup) (yn : Y.Nodup) : (links M X Y).Nodup := by
  induction X with
  | nil => simp [links]
  | cons x X ih =>
    have sep := List.nodup_cons.mp xn
    change (((Y.filter (M x)).map (Prod.mk x)) ++ links M X Y).Nodup
    refine List.nodup_append.mpr
      ⟨nodup_key (yn.filter _) (fun _ _ _ _ h => congrArg Prod.snd h),ih sep.2,?_⟩
    intro a ha d hd h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    rw [←h] at hd
    exact sep.1 (mem_links.mp hd).1

theorem length (M : α → β → Bool) (X : List α) (Y : List β) :
    (links M X Y).length = mass X (fun x => Y.countP (M x)) := by
  induction X with
  | nil => simp [links,mass]
  | cons x X ih =>
    change (((Y.filter (M x)).map (Prod.mk x)) ++ links M X Y).length =
      Y.countP (M x) + mass X (fun x => Y.countP (M x))
    rw [List.length_append,List.length_map,ih, List.countP_eq_length_filter]

theorem as_mass (X : List α) (M : α → Bool) :
    X.countP M = mass X (fun x => if M x then 1 else 0) := by
  induction X with
  | nil => simp [mass]
  | cons a X ih =>
    rw [List.countP_cons,ih,Nat.add_comm]
    rfl

theorem transpose (M : α → β → Bool) (X : List α) (Y : List β) :
    (links M X Y).length = (links (fun y x => M x y) Y X).length := by
  simp only [length,as_mass]
  exact Monitor.interchange X Y (fun x y => if M x y then 1 else 0)

theorem restrict_row [DecidableEq β] (M : β → Bool) {Y B : List β}
    (yn : Y.Nodup) (_bn : B.Nodup) (yb : Y ⊆ B) :
    B.countP M ≤ Y.countP M + (B.length - Y.length) := by
  let P := fun y => !M y
  have n : (Y.filter P).Nodup := yn.filter _
  have l := n.length_le_of_subset (List.filter_subset P yb)
  have eqY := Graph.length_filter_split Y M
  have eqB := Graph.length_filter_split B M
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  have sub := yn.length_le_of_subset yb
  change (Y.filter P).length ≤ (B.filter P).length at l
  dsimp only [P] at l
  omega

theorem small [DecidableEq β] (M : α → β → Bool) {X : List α}
    {Y B : List β} (yn : Y.Nodup) (bn : B.Nodup) (yb : Y ⊆ B)
    (u : Nat) (degrees : ∀ x ∈ X, 3900*u ≤ B.countP (M x))
    (loss : B.length - Y.length ≤ 1000*u) :
    2900*u*X.length ≤ (links M X Y).length := by
  rw [length,←mass_const]
  apply DegreeLedger.sum_map_le
  intro x hx
  have own := degrees x hx
  have take := restrict_row (M x) yn bn yb
  omega

/-- Cut arithmetic with a rationally scaled density. D is represented
by 4000*u, allowing all the bank sizes to be exact integers. -/
theorem from_large {n i k diff u e : Nat} (hn : 0 < n)
    (a : i ≤ n) (b : k ≤ n) (total : i+k = n+diff)
    (thick : 3200*u*(i*k) ≤ n*e) :
    2000*u*diff + 600*u*min i k ≤ e := by
  have h₁ : n*diff ≤ i*k := by
    have w := Nat.mul_le_mul_left (n-i) b
    have g := congrArg (fun x => n*x) total
    simp only [Nat.mul_add] at g
    rw [Nat.sub_mul,Nat.sub_mul] at w
    have f := Nat.mul_le_mul_right k a
    have l := Nat.mul_le_mul_right n a
    rw [Nat.mul_comm n i] at g
    omega
  have h₂ : n*min i k ≤ 2*(i*k) := by
    by_cases go : i ≤ k
    · rw [Nat.min_eq_left go,Nat.mul_comm n,←Nat.mul_assoc, Nat.mul_comm 2]
      have w := Nat.mul_le_mul_left i (show n ≤ 2*k by omega)
      rw [← Nat.mul_assoc] at w
      exact w
    · rw [Nat.min_eq_right (by omega),←Nat.mul_assoc]
      exact Nat.mul_le_mul_right k (by omega)
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [Nat.mul_add]
  calc
    _ = (2000*u)*(n*diff) + (600*u)*(n*min i k) := by
      rw [Nat.mul_left_comm n,Nat.mul_left_comm n]
    _ ≤ (2000*u)*(i*k) + (600*u)*(2*(i*k)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
    _ = 3200*u*(i*k) := by
      rw [Nat.mul_assoc 2000,Nat.mul_assoc 600,Nat.mul_left_comm u 2,Nat.mul_assoc 3200]
      omega
    _ ≤ _ := thick

def Conditions [DecidableEq α] [DecidableEq β] (M : α → β → Bool)
    (A : List α) (B : List β) (u : Nat) : Prop :=
  (∀ x ∈ A, 3900*u ≤ B.countP (M x)) ∧
  (∀ y ∈ B, 3900*u ≤ A.countP (fun x => M x y)) ∧
  (∀ X Y, X.Nodup → Y.Nodup → X ⊆ A → Y ⊆ B →
    1000*u ≤ X.length → 1000*u ≤ Y.length →
    3200*u*(X.length*Y.length) ≤ A.length*(links M X Y).length)

theorem room [DecidableEq α] [DecidableEq β] {M : α → β → Bool}
    {A : List α} {B : List β} {u : Nat}
    (nA : A.Nodup) (nB : B.Nodup) (sz : A.length = B.length)
    (C : Conditions M A B u) (X : List α) (Y : List β)
    (xn : X.Nodup) (yn : Y.Nodup) (sa : X ⊆ A) (sb : Y ⊆ B)
    (d : Nat) (hd : X.length+Y.length=A.length+d) (pos : 0 < d) :
    2000*u*d + 2*(300*u)*min X.length Y.length ≤ (links M X Y).length := by
  have i := xn.length_le_of_subset sa
  have k := yn.length_le_of_subset sb
  by_cases x : X.length ≤ 1000*u
  · have e := small M yn nB sb u (X:=X) (fun t ht => C.1 t (sa ht)) (by omega)
    have m := Nat.mul_le_mul_left u (show d ≤ X.length by omega)
    have l := Nat.mul_le_mul_left u (Nat.min_le_left X.length Y.length)
    rw [Nat.mul_assoc 2900] at e
    simp only [Nat.mul_assoc]
    omega
  by_cases y : Y.length ≤ 1000*u
  · rw [transpose]
    have e := small (fun y x => M x y) xn nA sa u (X:=Y)
      (fun t ht => C.2.1 t (sb ht)) (by omega)
    have m := Nat.mul_le_mul_left u (show d ≤ Y.length by omega)
    have l := Nat.mul_le_mul_left u (Nat.min_le_right X.length Y.length)
    rw [Nat.mul_assoc 2900] at e
    simp only [Nat.mul_assoc]
    omega
  have e := C.2.2 X Y xn yn sa sb (by omega) (by omega)
  rw [←Nat.mul_assoc 2 300]
  exact from_large (by omega) i (by omega) hd e

end Rect
end BHPT.PathCase
