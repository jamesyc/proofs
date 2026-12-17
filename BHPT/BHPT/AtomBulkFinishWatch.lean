module
public import BHPT.AtomBulkFinishLedger

@[expose] public section

/-! Singleton tests for physical use, marked slots and other bounded
observables of the selected native tuples. The input is a list of genuine
distinct token addresses, not a declaration that a matching is good. -/
namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j → AtomTemplate v g}

abbrev BulkSite (v g j : Nat) := Fin (AtomResourceCount j v g)

structure BulkWatch (S : Fin j → AtomTemplate v g) where
  sites : List (BulkSite v g j)
  distinct : sites.Nodup
  coeff : BulkSite v g j → AtomChoice S → Rat

namespace BulkWatch

def bounded (W : BulkWatch S) (C : Rat) : Prop :=
  ∀ x ∈ W.sites, ∀ t : AtomChoice S, Box (W.coeff x t) C

def perTuple (W : BulkWatch S) (t : AtomChoice S) : Rat :=
  (W.sites.map (fun x => if x ∈ t.2.footprint t.1 then W.coeff x t else 0)).sum

def cost (W : BulkWatch S) (P : List (AtomChoice S)) : Rat :=
  (P.map W.perTuple).sum

def mean (W : BulkWatch S) (T : List (AtomChoice S)) (a : Fin T.length → Rat) : Rat :=
  ((List.finRange T.length).map (fun e => a e * W.perTuple T[e.val])).sum

def factor (T : List (AtomChoice S)) (a : Fin T.length → Rat) (W : BulkWatch S)
    (x : BulkSite v g j) : Factor (AtomResourceCount j v g) T.length :=
  initialiseFactor (atomChoiceHypergraph T) a ⟨x,0,0,fun e => W.coeff x T[e.val]⟩

def test (T : List (AtomChoice S)) (a : Fin T.length → Rat) (W : BulkWatch S) :
    ProductTest (AtomResourceCount j v g) T.length :=
  W.sites.map fun x => [factor T a W x]

theorem degree (W : BulkWatch S) (T : List (AtomChoice S)) (a : Fin T.length → Rat)
    (x : BulkSite v g j) : count (test T a W) (fun t => hasSite t x) ≤ 1 := by
  unfold test count
  rw [List.filter_map,List.length_map]
  have nd := W.distinct.filter (fun z => hasSite [factor T a W z] x)
  refine List.Nodup.length_le_of_subset nd (l₂ := [x]) ?_
  intro y h
  have e : hasSite [factor T a W y] x = true := (List.mem_filter.mp h).2
  have ey : y=x := by simpa [hasSite,factor,initialiseFactor] using e
  exact List.mem_singleton.mpr ey

theorem certificate (T : List (AtomChoice S)) (a : Fin T.length → Rat)
    (B : Nat) (B1 : 1≤B) (C : Rat) (C0 : 0≤C)
    (weights : ∀ f, 0≤a f)
    (cap : ∀ x, rowStock (initial (atomChoiceHypergraph T)) x a ≤ 1)
    (L : List (BulkWatch S)) (bound : ∀ W ∈ L,W.bounded C) :
    FractionalTests (atomChoiceHypergraph T) a B 1 C (BulkWatch S) L (test T a) sites where
  boxed := by
    intro W hW t ht f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain rfl := List.mem_singleton.mp hf
    let F : Factor (AtomResourceCount j v g) T.length := ⟨x,0,0,fun e => W.coeff x T[e.val]⟩
    have base : Box F.base C := by change Box 0 C; constructor <;> grind
    have vals : ∀ e,Box (F.value e) C := fun _ => bound W hW x hx _
    exact ⟨base,observation_convex _ a F C base vals weights (cap x),vals⟩
  initial := by
    intro W _ t ht f hf
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    obtain rfl := List.mem_singleton.mp hf
    rfl
  shape := by
    intro W _ t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨B1,by simp⟩
  degree := fun W _ => W.degree T a
  covers := by
    intro W _ t ht f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
    obtain rfl := List.mem_singleton.mp hf
    exact hx
  nd := fun W _ => W.distinct

private theorem find_unique_weight {α : Type} (L : List α) (p : α → Bool) (w : α → Rat)
    (unique : L.Pairwise (fun x y => p x = true → p y = true → False)) :
    ((L.find? p).map w).getD 0 = (L.map (fun x => if p x then w x else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.find?_cons,List.map_cons,List.sum_cons]
    cases h : p a with
    | false =>
      simpa only [h,Bool.false_eq_true,ite_false,Rat.zero_add] using ih (List.pairwise_cons.mp unique).2
    | true =>
      have off : L.map (fun x => if p x then w x else 0) = L.map (fun _ => (0:Rat)) := by
        apply List.map_congr_left
        intro y hy
        exact ite_eq_right ((List.pairwise_cons.mp unique).1 y hy h)
      simp [off,rat_sum_const,Rat.add_zero]

theorem actual (W : BulkWatch S) (T : List (AtomChoice S)) (a : Fin T.length → Rat)
    (A : State (atomChoiceHypergraph T)) :
    actualTest A (test T a W) = W.cost (paidChoices T A) := by
  let p (x : BulkSite v g j) (e : Fin T.length) := decide (x∈(atomChoiceHypergraph T).support e)
  let f (x : BulkSite v g j) (e : Fin T.length) := if p x e then W.coeff x T[e.val] else 0
  have h (x : BulkSite v g j) : actualProduct A [factor T a W x] = (A.matching.map (f x)).sum := by
    have u : A.matching.Pairwise (fun i j => p x i = true → p x j = true → False) :=
      A.disjoint.imp (fun d i j => d x (of_decide_eq_true i) (of_decide_eq_true j))
    simp only [actualProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
    exact find_unique_weight A.matching (p x) (fun e => W.coeff x T[e.val]) u
  unfold actualTest test cost paidChoices
  rw [List.map_map,List.map_map]
  have eq : (actualProduct A ∘ (fun x => [factor T a W x])) = fun x => (A.matching.map (f x)).sum :=
    funext h
  rw [eq,rat_sum_map_swap W.sites A.matching f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only [f,p]
  by_cases hx : x∈(atomChoiceHypergraph T).support e
  · rw [ite_eq_left (decide_eq_true hx)]
    exact (ite_eq_left hx).symm
  · rw [ite_eq_right (fun h => hx (of_decide_eq_true h))]
    exact (ite_eq_right hx).symm

theorem reference (W : BulkWatch S) (T : List (AtomChoice S)) (a : Fin T.length → Rat) :
    referenceTest (test T a W) = W.mean T a := by
  let f (x : BulkSite v g j) (e : Fin T.length) :=
    if x ∈ T[e.val].2.footprint T[e.val].1 then a e * W.coeff x T[e.val] else 0
  have h (x : BulkSite v g j) :
      referenceProduct [factor T a W x] = ((List.finRange T.length).map (f x)).sum := by
    simp only [referenceProduct,factor,initialiseFactor,originalObservation,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero,Rat.zero_add,
      rowStock,tracked_initial_support]
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    dsimp only [f]
    by_cases hx : x∈(atomChoiceHypergraph T).support e
    · rw [ite_eq_left (decide_eq_true hx)]
      exact (ite_eq_left hx).symm
    · rw [ite_eq_right (fun h => hx (of_decide_eq_true h))]
      exact (ite_eq_right hx).symm
  unfold referenceTest test mean
  rw [List.map_map]
  have eq : (referenceProduct ∘ (fun x => [factor T a W x])) =
      fun x => ((List.finRange T.length).map (f x)).sum := funext h
  rw [eq,rat_sum_map_swap W.sites (List.finRange T.length) f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  unfold perTuple
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  dsimp only [f]
  split <;> simp

end BulkWatch
end BHPT.AtomPrep
