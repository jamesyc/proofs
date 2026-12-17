module
public import BHPT.Degrees

@[expose] public section

/-! The finite degree bookkeeping for deleting core leaves, their fellow
leaf parents, and all branch vertices. These lemmas are independent of
how the resulting degree-two chains are found. -/

namespace BHPT.DegreeLedger

abbrev Entry := Nat × Bool

def leaf (a : Entry) : Bool := a.1 == 1
def branch (a : Entry) : Bool := decide (3 ≤ a.1)
def removed (a : Entry) : Bool := a.2 || branch a
def charge (a : Entry) : Nat := if removed a then a.1-1 else 0

def count (L : List α) (test : α → Bool) : Nat :=
  (L.map fun a => if test a then 1 else 0).sum

theorem count_eq_length_filter (L : List α) (test : α → Bool) :
    count L test = (L.filter test).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : test a <;> simp [count, h, count] at ih ⊢ <;> omega

theorem sum_map_le (L : List α) (f g : α → Nat) (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem sum_map_const (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = c*L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Nat.mul_add, Nat.add_comm]

theorem excess_identity (L : List Entry) (nonzero : ∀ a ∈ L, 1 ≤ a.1) :
    (L.map Prod.fst).sum + count L leaf =
      2*L.length + (L.map (fun a => a.1-2)).sum := by
  have eq : (L.map (fun a => a.1+(if leaf a then 1 else 0))).sum =
      (L.map (fun a => 2+(a.1-2))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    have h := nonzero a ha
    by_cases e : a.1=1 <;> simp [leaf,e] <;> omega
  simpa only [Graph.sum_map_add, sum_map_const, count] using eq

theorem branch_le_excess (L : List Entry) :
    count L branch ≤ (L.map (fun a => a.1-2)).sum := by
  apply sum_map_le
  intro a _
  by_cases h : 3 ≤ a.1 <;> simp [branch,h] <;> omega

theorem leaf_le_parent (L : List Entry) (mark : ∀ a ∈ L, a.1=1 → a.2 = true) :
    count L leaf ≤ count L Prod.snd := by
  apply sum_map_le
  intro a ha
  by_cases e : a.1=1
  · simp [leaf,e,mark a ha e]
  · simp [leaf,e]

theorem removal_bound (L : List Entry) :
    count L removed ≤ count L Prod.snd + count L branch := by
  unfold count
  rw [← Graph.sum_map_add]
  apply sum_map_le
  intro a _
  cases h : a.2 <;> simp [removed,h]

theorem charged_bound (L : List Entry)
    (nonzero : ∀ a ∈ L, 1 ≤ a.1) (mark : ∀ a ∈ L, a.1=1 → a.2 = true) :
    (L.map charge).sum + count L leaf ≤
      count L Prod.snd + count L branch + (L.map (fun a => a.1-2)).sum := by
  simp only [count, ← Graph.sum_map_add]
  apply sum_map_le
  intro a ha
  have hd := nonzero a ha
  by_cases h₁ : a.1=1
  · simp [charge,leaf,branch,removed,h₁,mark a ha h₁]
  · by_cases h₃ : 3 ≤ a.1
    · cases hs : a.2 <;> simp [charge,leaf,branch,removed,h₁,h₃,hs] <;> omega
    · cases hs : a.2 <;> simp [charge,leaf,branch,removed,h₁,h₃,hs] <;> omega

theorem cut_degree_identity (L : List Entry) (nonzero : ∀ a ∈ L, 1 ≤ a.1) :
    (L.map (fun a => if removed a then a.1 else 0)).sum =
      (L.map charge).sum + count L removed := by
  unfold count
  rw [← Graph.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hd := nonzero a ha
  by_cases h : removed a <;> simp [charge,h] <;> omega

/-- Integer form of the paper's core cuts, before binding list entries
to the actual core vertices. -/
theorem tree_core_bounds (L : List Entry) {p : Nat} (large : 2 ≤ L.length)
    (nonzero : ∀ a ∈ L, 1 ≤ a.1) (mark : ∀ a ∈ L, a.1=1 → a.2 = true)
    (parents : count L Prod.snd ≤ p)
    (handshake : (L.map Prod.fst).sum = 2*(L.length-1)) :
    count L removed ≤ 2*p ∧ (L.map charge).sum + 1 ≤ 2*p := by
  have h₁ := excess_identity L nonzero
  have h₂ := removal_bound L
  have h₃ := charged_bound L nonzero mark
  have h₄ := leaf_le_parent L mark
  have h₅ := branch_le_excess L
  omega

end BHPT.DegreeLedger
