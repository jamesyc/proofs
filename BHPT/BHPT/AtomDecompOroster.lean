module
public import BHPT.AtomDecompOport

@[expose] public section

/-! Walk a roster through exact predecessor lists, including mixed
direct/bridge chains. Multiplicity is deliberate: when the same
target is reached twice both charges remain. -/
namespace BHPT.AtomPrep
open Decomp

inductive Hop where
  | direct
  | bridge
  | both

namespace AnchorTopology
variable {T : Tree} {K : Nat} (D : AnchorTopology T K)

def back (s : Hop) (a : Fin T.order) :=
  match s with
  | .direct => D.direct a
  | .bridge => D.bridge a
  | .both => D.earlier a

theorem back_sub (s a) : D.back s a ⊆ D.earlier a := by
  cases s with
  | direct => exact fun _ m => List.mem_append_left _ m
  | bridge => exact fun _ m => List.mem_append_right _ m
  | both => exact fun _ m => m

theorem back_length (s a) : (D.back s a).length≤(D.earlier a).length := by
  unfold earlier
  rw [List.length_append]
  cases s
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _
  · exact Nat.le_of_eq (List.length_append ..)

def follow (D : AnchorTopology T K) (p : List Hop) (a : Fin T.order) : List (Fin T.order) :=
  match p with
  | [] => [a]
  | s::p => (D.back s a).flatMap (follow D p)

theorem follow_one (s a) : D.follow [s] a=D.back s a := by
  exact List.flatMap_singleton' _

theorem follow_two (s t a) : D.follow [s,t] a=(D.back s a).flatMap (D.back t) := by
  rw [follow]
  exact congrArg (List.flatMap · (D.back s a)) (funext (D.follow_one t))

theorem follow_cost (small : ∀ a,(D.earlier a).length≤2) (p : List Hop) (a) :
    (D.follow p a).length≤2^p.length := by
  induction p generalizing a with
  | nil => simp [follow]
  | cons s p ih =>
    rw [follow,List.length_flatMap,List.length_cons,Nat.pow_succ]
    apply Nat.le_trans (sum_bounded _ _ _ (fun y _ => ih y))
    exact Nat.mul_le_mul_left _ (Nat.le_trans (D.back_length s a) (small a))

theorem follow_retained (good : Fin T.order→Prop)
    (next : ∀ a,∀ x∈D.earlier a,good x) {a} (ha : good a) (p : List Hop) :
    ∀ x∈D.follow p a,good x := by
  induction p generalizing a with
  | nil =>
    intro x h
    rw [follow,List.mem_singleton] at h
    exact h.symm ▸ ha
  | cons s p ih =>
    intro x h
    rw [follow] at h
    obtain ⟨y,m,n⟩ := List.mem_flatMap.mp h
    exact ih (next _ _ (D.back_sub s a m)) _ n

end AnchorTopology

namespace AtomDecomposition
variable {g K w N : Nat} {F : Family g} {D : AtomDecomposition F K} {L : Fin g→Nat}

def NoHubPredecessor (D : AtomDecomposition F K) : Prop :=
  ∀ i,∀ a,∀ x∈(D i).earlier a,x∉(D i).hubs

theorem Sound.no_hub (h : D.Sound) : D.NoHubPredecessor :=
  fun i _ _ v => (h i).previous_nonhub v

theorem Trim.no_hub (C : D.Trim) : C.body.NoHubPredecessor :=
  fun i _ _ v => (C.cuts i).source.previous_nonhub v

namespace Expansion
variable (R : D.Expansion)

noncomputable def roster (i) (u : Face) (p : List Hop) (a) :=
  (R.port i u a).flatMap ((D i).follow p)

theorem roster_here (i u a) : R.roster i u [] a=R.port i u a := by
  exact List.flatMap_singleton' _

theorem roster_one (i u s a x) : x∈R.roster i u [s] a ↔ ∃ y∈R.port i u a,
    x∈(D i).back s y := by
  simp only [roster,List.mem_flatMap,AnchorTopology.follow_one]

theorem roster_two (i u s t a x) : x∈R.roster i u [s,t] a ↔ ∃ y∈R.port i u a,
    ∃ z∈(D i).back s y,x∈(D i).back t z := by
  simp only [roster,List.mem_flatMap,AnchorTopology.follow_two]

theorem roster_cost (b : D.Costed w N L) (i u p a) :
    (R.roster i u p a).length≤2^p.length := by
  rw [roster,List.length_flatMap]
  exact Nat.le_trans (sum_bounded _ _ _ (fun y _ => (D i).follow_cost (b.short i) p y))
    (Nat.le_trans (Nat.mul_le_mul_left _ (R.port_small i u a)) (Nat.le_of_eq (Nat.mul_one _)))

theorem roster_subset (b : D.Costed w N L) (i u p a) :
    R.roster i u p a⊆(D i).anchors := by
  intro x h
  obtain ⟨y,m,n⟩ := List.mem_flatMap.mp h
  exact (D i).follow_retained _ (b.previous i) (b.anchor (R.port_subset i u a m)).1 p _ n

theorem roster_nonhub (b : D.Costed w N L) (nh : D.NoHubPredecessor) (i u p a) :
    ∀ x∈R.roster i u p a,x∉(D i).hubs := by
  intro x h
  obtain ⟨y,m,n⟩ := List.mem_flatMap.mp h
  exact (D i).follow_retained _ (nh i) (b.anchor (R.port_subset i u a m)).2 p _ n

end Expansion
end AtomDecomposition
end BHPT.AtomPrep
