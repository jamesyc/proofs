module
public import BHPT.SmallCoreLayers

@[expose] public section

/-! Exact set and edge-copy identities for the near-regular
balanced-expansion capacity lemma. No degree or parity assumptions are
hidden in the identities. -/
namespace BHPT.SmallCore

theorem enlarge_labels [DecidableEq α] {A B : List α} (a : A.Nodup) (b : B.Nodup)
    (ab : A⊆B) (k : Nat) (lower : A.length≤k) (upper : k≤B.length) :
    ∃ C : List α, C.Nodup ∧ A⊆C ∧ C⊆B ∧ C.length=k := by
  let R := Hall.without B A
  let P := R.take (k-A.length)
  have hsplit : A.length+R.length=B.length := Hall.length_without b a ab
  have take_le : k-A.length≤R.length := by omega
  have count : P.length=k-A.length := by
    change (R.take (k-A.length)).length=_
    rw [List.length_take,Nat.min_eq_left take_le]
  have sub : P ⊆ R := List.take_subset _ _
  have ndR : R.Nodup := Hall.without_nodup b
  have nd : P.Nodup := ndR.sublist (List.take_sublist _ _)
  refine ⟨A++P,Hall.disjoint_concat a nd sub,fun _ h => List.mem_append_left _ h,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ab hx
    · exact (Hall.mem_without.mp (sub hx)).1
  · rw [List.length_append,count]
    omega

/-- Indexed finite complement, in the original vertex roster. -/
def complement (X : List (Fin m)) := Hall.without (List.finRange m) X

@[simp] theorem mem_complement (X : List (Fin m)) (x : Fin m) :
    x∈complement X ↔ x∉X := by simp [complement]

theorem complement_nodup (X : List (Fin m)) : (complement X).Nodup :=
  Hall.without_nodup (List.nodup_finRange _)

theorem complement_length (X : List (Fin m)) (nd : X.Nodup) :
    X.length+(complement X).length=m := by
  simpa only [complement,List.length_finRange] using
    Hall.length_without (L := List.finRange m) (List.nodup_finRange _) nd
      (fun x _ => List.mem_finRange x)

theorem cast_mass_interval (X : List α) (q : α→Nat) (lo hi : Rat)
    (band : ∀ x∈X, lo≤(q x : Rat) ∧ (q x : Rat)≤hi) :
    (X.length : Rat)*lo≤(mass X q : Rat) ∧
      (mass X q : Rat) ≤ (X.length : Rat)*hi := by
  induction X with
  | nil => simp [mass]
  | cons x X ih =>
    obtain ⟨lx,ux⟩ := band x (List.mem_cons_self ..)
    obtain ⟨ls,us⟩ := ih (fun y hy => band y (List.mem_cons_of_mem _ hy))
    change ((X.length+1:Nat):Rat)*lo ≤ ((q x+mass X q:Nat):Rat) ∧
      ((q x+mass X q:Nat):Rat)≤((X.length+1:Nat):Rat)*hi
    rw [Rat.natCast_add,Rat.natCast_add]
    constructor
    · grind
    · grind

namespace BipartiteCopies

variable {l r p : Nat} (G : BipartiteCopies l r p)

def between (X : List (Fin l)) (Y : List (Fin r)) : List (Fin p) :=
  (List.finRange p).filter fun e => decide (G.left e∈X ∧ G.right e∈Y)

theorem between_nodup (X : List (Fin l)) (Y : List (Fin r)) :
    (G.between X Y).Nodup := (List.nodup_finRange _).filter _

@[simp] theorem mem_between (X : List (Fin l)) (Y : List (Fin r)) (e : Fin p) :
    e∈G.between X Y ↔ G.left e∈X ∧ G.right e∈Y := by simp [between]

theorem between_mono {A X : List (Fin l)} {B Y : List (Fin r)}
    (left : A⊆X) (right : B⊆Y) :
    (G.between A B).length ≤ (G.between X Y).length := by
  apply (G.between_nodup A B).length_le_of_subset
  intro e h
  obtain ⟨hx,hy⟩ := (G.mem_between _ _ _).mp h
  exact (G.mem_between _ _ _).mpr ⟨left hx,right hy⟩

theorem between_crossing (X : List (Fin l)) (Y : List (Fin r)) :
    G.between X (complement Y)=G.crossing X Y := by
  unfold between crossing
  apply List.filter_congr
  intro e _
  simp

theorem crossing_complement (X : List (Fin l)) (Y : List (Fin r)) :
    G.crossing X (complement Y)=G.between X Y := by
  classical
  unfold crossing between
  apply List.filter_congr
  intro e _
  simp

theorem right_mass (Y : List (Fin r)) (nd : Y.Nodup) :
    mass Y G.rightDegree =
      ((List.finRange p).filter fun e => decide (G.right e∈Y)).length :=
  mass_bucket Y nd _ G.right

theorem row_partition (X : List (Fin l)) (Y : List (Fin r)) (nd : X.Nodup) :
    (G.between X Y).length+(G.between X (complement Y)).length=mass X G.leftDegree := by
  rw [G.left_mass X nd]
  let L := (List.finRange p).filter fun e => decide (G.left e∈X)
  have h := Graph.length_filter_split L (fun e => decide (G.right e∈Y))
  have e₁ : L.filter (fun e => decide (G.right e∈Y)) = G.between X Y := by
    unfold L between
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp [Bool.and_comm]
  have e₂ : L.filter (fun e => !decide (G.right e∈Y)) = G.between X (complement Y) := by
    unfold L between
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp [Bool.and_comm]
  rwa [e₁,e₂] at h

theorem col_partition (X : List (Fin l)) (Y : List (Fin r)) (nd : Y.Nodup) :
    (G.between X Y).length+(G.between (complement X) Y).length=mass Y G.rightDegree := by
  rw [G.right_mass Y nd]
  let L := (List.finRange p).filter fun e => decide (G.right e∈Y)
  have h := Graph.length_filter_split L (fun e => decide (G.left e∈X))
  have e₁ : L.filter (fun e => decide (G.left e∈X)) = G.between X Y := by
    unfold L between
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp
  have e₂ : L.filter (fun e => !decide (G.left e∈X)) = G.between (complement X) Y := by
    unfold L between
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp
  rwa [e₁,e₂] at h

end BipartiteCopies
end BHPT.SmallCore
