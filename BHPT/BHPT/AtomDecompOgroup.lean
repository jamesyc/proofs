module
public import BHPT.AtomDecompOroster

@[expose] public section

/-! Exact first- and second-predecessor regrouping, valid for
every deterministic nonnegative weight and arbitrary target prices.
Face and path selectors use the real chronologically sorted names. -/
namespace BHPT.AtomPrep
open Decomp

namespace Tariff
variable {α β : Type} [DecidableEq β]

theorem point_sum (U : List β) (d : U.Nodup) {b : β} (m : b∈U) (q : β→Nat) :
    (U.map (fun x => (if decide (b=x) then 1 else 0)*q x)).sum=q b := by
  induction U with
  | nil => cases m
  | cons a U ih =>
    have k := List.nodup_cons.mp d
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|h
    · have t : (U.map (fun x => (if decide (b=x) then 1 else 0)*q x)).sum=0 := by
        rw [List.map_congr_left (g:=fun _ => 0) (fun x m => by
          have e : b≠x := fun g => k.1 (g.symm ▸ m)
          simp [e]),DegreeLedger.sum_map_const,Nat.zero_mul]
      rw [t]; simp
    · have ne : b≠a := fun g => k.1 (g ▸ h)
      rw [ih k.2 h]
      simp [ne]

theorem multiplicity (U : List β) (d : U.Nodup) (V : List β) (m : V⊆U) (q : β→Nat) :
    (U.map (fun x => V.countP (fun y => decide (y=x))*q x)).sum=(V.map q).sum := by
  induction V with
  | nil => simp [DegreeLedger.sum_map_const]
  | cons p V ih =>
    have e := point_sum U d (m (List.mem_cons_self ..)) q
    have t := ih (fun _ h => m (List.mem_cons_of_mem _ h))
    simp only [List.countP_cons,Nat.add_mul,List.map_cons,List.sum_cons]
    rw [Graph.sum_map_add,t,e,Nat.add_comm]

theorem scale_right (J : List α) (f : α→Nat) (k : Nat) :
    (J.map f).sum*k=(J.map (fun x => f x*k)).sum := by
  rw [Nat.mul_comm,←scalar]
  exact congrArg List.sum (List.map_congr_left fun _ _ => Nat.mul_comm ..)

def issue (J : List α) (f : α→Nat) (bill : α→List β) (x : β) :=
  (J.map fun a => f a*(bill a).countP (fun y => decide (y=x))).sum

theorem receipts (U : List β) (d : U.Nodup)
    (J : List α) (f : α→Nat) (bill : α→List β) (good : ∀ a∈J,bill a⊆U) (q : β→Nat) :
    (U.map fun x => issue J f bill x*q x).sum =
      (J.map fun a => f a*((bill a).map q).sum).sum := by
  simp only [issue,scale_right,Nat.mul_assoc]
  rw [swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  exact (scalar U (fun x => (bill a).countP (fun y => decide (y=x))*q x) (f a)).trans
    (congrArg (Nat.mul (f a)) (multiplicity U d _ (good a m) q))

theorem width (U : List β) (d : U.Nodup)
    (J : List α) (f : α→Nat) (bill : α→List β) (good : ∀ a∈J,bill a⊆U)
    (k : Nat) (lim : ∀ a∈J,(bill a).length≤k) :
    (U.map (issue J f bill)).sum ≤ k*(J.map f).sum := by
  have t := receipts U d J f bill good (fun _ => 1)
  simp only [Nat.mul_one,DegreeLedger.sum_map_const,Nat.one_mul] at t
  rw [t,←scalar]
  exact DegreeLedger.sum_map_le _ _ _ (fun a m =>
    Nat.le_trans (Nat.mul_le_mul_left _ (lim a m)) (Nat.le_of_eq (Nat.mul_comm ..)))

def billHit (q : β→Bool) (V : List β) : Prop := ∃ p∈V,q p=true

omit [DecidableEq β] in
theorem any_hit (q : β→Bool) (V : List β) (h : billHit q V) :
    1≤(V.map fun b => if q b then 1 else 0).sum := by
  obtain ⟨b,m,z⟩ := h
  have w := point m (fun x => if q x then 1 else 0)
  rw [ite_eq_left z] at w
  exact w

open Classical in
theorem capture (U : List β) (d : U.Nodup)
    (J : List α) (f : α→Nat) (bill : α→List β) (good : ∀ a∈J,bill a⊆U)
    (q : β→Bool) (m : α→Prop) (captured : ∀ a∈J,m a→billHit q (bill a)) :
    (J.map fun a => if m a then f a else 0).sum≤
      ((U.filter q).map (issue J f bill)).sum := by
  have e : (fun x => if q x then issue J f bill x else 0) =
      (fun x => issue J f bill x * (if q x then 1 else 0)) := by
    funext x
    by_cases b : q x <;> simp [b]
  rw [filter,e,receipts U d J f bill good (fun x => if q x then 1 else 0)]
  apply DegreeLedger.sum_map_le
  intro a ma
  by_cases t : m a
  · rw [ite_eq_left t]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (any_hit _ _ (captured a ma t)))
  · rw [ite_eq_right t]
    exact Nat.zero_le _

end Tariff

namespace AtomDecomposition.Expansion
variable {g K w N v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)

noncomputable def due (i) (u : Face) (p : List Hop) (f : Fin D.jobs.length→Nat) :=
  Tariff.issue (D.atGuest i) f (R.roster i u p)

theorem regroup (b : D.Costed w N L) (i u p f) (q : Fin (F i).order→Nat) :
    ((D i).anchors.map fun z => R.due i u p f z*q z).sum =
      ((D.atGuest i).map fun a => f a*((R.roster i u p a).map q).sum).sum :=
  Tariff.receipts _ (b.anchors i) _ _ _ (fun a _ => R.roster_subset b i u p a) q

theorem due_total (b : D.Costed w N L) (i u p f) :
    ((D i).anchors.map (R.due i u p f)).sum ≤
      2^p.length*((D.atGuest i).map f).sum :=
  Tariff.width _ (b.anchors i) _ _ _ (fun a _ => R.roster_subset b i u p a)
    _ (fun a _ => R.roster_cost b i u p a)

theorem due_roles (b : D.Costed w N L) (i u p f)
    (label : (j : Fin g)→Fin (F j).order→Fin v) (s : Fin g→Fin v→Bool) (e : Edge v→Bool)
    (cap : ∀ a∈D.atGuest i, f a ≤ (R.table label s e a).rowWeight) :
    ((D i).anchors.map (R.due i u p f)).sum ≤ 2^p.length*((F i).order+2*(F i).size) :=
  Nat.le_trans (R.due_total b i u p f) (Nat.mul_le_mul_left _
    (Nat.le_trans (DegreeLedger.sum_map_le _ _ _ cap) (R.total label s e b i)))

open Classical in
theorem loss_to_due (b : D.Costed w N L) (i u p f)
    (label : Fin (F i).order→Fin v) (q : Fin v→Bool) (bad : Fin D.jobs.length→Prop)
    (hit : ∀ a∈D.atGuest i,bad a→∃ z∈R.roster i u p a,q (label z)=true) :
    ((D.atGuest i).map fun a => if bad a then f a else 0).sum ≤
      (((D i).anchors.filter (fun z => q (label z))).map (R.due i u p f)).sum :=
  Tariff.capture _ (b.anchors i) _ _ _ (fun a _ => R.roster_subset b i u p a)
    (fun z => q (label z)) bad hit

end AtomDecomposition.Expansion
end BHPT.AtomPrep
