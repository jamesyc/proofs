module
public import BHPT.SmallCoreDamagedPair

@[expose] public section

/-! Mixed §7, second payment: combine the remaining palettes from all
incoming oriented pairs and use every physical tail–head address
exactly once. The guest axis is independent of the host-axis sizes. -/
namespace BHPT.SmallCore.BipartiteCopies
open Prescribed

variable {m b p : Nat}

theorem uniform_exact_lists {α : Type} [DecidableEq α] (G : BipartiteCopies m b p)
    (pool : Fin b→List α) (degree : Nat)
    (guestFit : ∀ a,G.leftDegree a≤degree)
    (tailFull : ∀ x,G.rightDegree x=degree)
    (distinct : ∀ x,(pool x).Nodup) (full : ∀ x,(pool x).length=degree) :
    ∃ c : Fin p→α,(∀ e,c e∈pool (G.right e)) ∧
      (∀ e f,G.left e=G.left f→c e=c f→e=f) ∧
      (∀ e f,G.right e=G.right f→c e=c f→e=f) ∧
      ∀ x y,y∈pool x→∃ e,G.right e=x ∧ c e=y := by
  obtain ⟨c,legal,guest,tail⟩ := G.galvin guestFit
    (fun x => Nat.le_of_eq (tailFull x)) (fun e => pool (G.right e))
    (fun e => distinct (G.right e)) (fun e => Nat.le_of_eq (full (G.right e)).symm)
  refine ⟨c,legal,guest,tail,?_⟩
  intro x y hy
  let E := bucket (List.finRange p) G.right x
  let made := E.map c
  have en : E.Nodup := (List.nodup_finRange _).filter _
  have mn : made.Nodup := by
    apply List.pairwise_map.mpr
    apply en.imp_of_mem
    intro a f am fm ne same
    have ax : G.right a=x := of_decide_eq_true (List.mem_filter.mp am).2
    have fx : G.right f=x := of_decide_eq_true (List.mem_filter.mp fm).2
    exact ne (tail a f (ax.trans fx.symm) same)
  have sub : made⊆pool x := by
    intro sh hm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp hm
    have ex : G.right e=x := of_decide_eq_true (List.mem_filter.mp em).2
    rw [←ex]
    exact legal e
  have eq : made.length=(pool x).length := by
    rw [List.length_map,full]
    exact tailFull x
  have uses : y∈made := by
    apply Classical.byContradiction
    intro hm
    have cut : made⊆(pool x).erase y := by
      intro z zm
      have ne : z≠y := fun h => hm (h ▸ zm)
      exact (List.mem_erase_of_ne ne).mpr (sub zm)
    have k := mn.length_le_of_subset cut
    rw [eq,List.length_erase_of_mem hy] at k
    have prior := List.length_pos_of_mem hy
    omega
  obtain ⟨e,em,col⟩ := List.mem_map.mp uses
  exact ⟨e,of_decide_eq_true (List.mem_filter.mp em).2,col⟩

namespace Prescribed

variable {l : Nat}

/-- A second tail's colors are physical, block-indexed neighbors, not
abstract color names shared across different blocks. -/
def pooledHeads (blocks : List (Fin l)) (heads : Fin l→Fin b→List (Fin b))
    (x : Fin b) : List (Fin l × Fin b) :=
  blocks.flatMap (fun j => (heads j x).map (fun y => (j,y)))

theorem pooled_heads_mem {blocks : List (Fin l)} {heads : Fin l→Fin b→List (Fin b)}
    {x : Fin b} {j : Fin l} {y : Fin b} :
    (j,y)∈pooledHeads blocks heads x ↔ j∈blocks ∧ y∈heads j x := by
  constructor
  · intro h
    obtain ⟨k,km,p⟩ := List.mem_flatMap.mp h
    obtain ⟨v,vm,eq⟩ := List.mem_map.mp p
    cases eq
    exact ⟨km,vm⟩
  · rintro ⟨jm,ym⟩
    exact List.mem_flatMap.mpr ⟨j,jm,List.mem_map.mpr ⟨y,ym,rfl⟩⟩

theorem pooled_heads_nd {blocks : List (Fin l)} (bn : blocks.Nodup)
    {heads : Fin l→Fin b→List (Fin b)} (once : ∀ j∈blocks,∀ x,(heads j x).Nodup)
    (x : Fin b) : (pooledHeads blocks heads x).Nodup := by
  unfold pooledHeads
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j jm => List.Pairwise.map (fun y => (j,y)) (fun _ _ ne eq => ne (congrArg Prod.snd eq)) (once j jm x),?_⟩
  apply bn.imp
  intro i j ne a am c cm eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp am
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp cm
  exact ne (congrArg Prod.fst eq)

theorem pooled_heads_size {blocks : List (Fin l)} {heads : Fin l→Fin b→List (Fin b)}
    (s : Fin l→Nat) (full : ∀ j∈blocks,∀ x,(heads j x).length=s j) (x : Fin b) :
    (pooledHeads blocks heads x).length=mass blocks s := by
  unfold pooledHeads mass
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro j jm
  rw [List.length_map,full j jm x]

/-- All previously unspent outgoing addresses from this block are
now consumed. Equality is checked separately at each actual tail. -/
theorem finish_second (G : BipartiteCopies m b p)
    (blocks : List (Fin l)) (bn : blocks.Nodup)
    (heads : Fin l→Fin b→List (Fin b)) (s : Fin l→Nat)
    (once : ∀ j∈blocks,∀ x,(heads j x).Nodup)
    (full : ∀ j∈blocks,∀ x,(heads j x).length=s j)
    (guestFit : ∀ a,G.leftDegree a≤mass blocks s)
    (tailFull : ∀ x,G.rightDegree x=mass blocks s) :
    ∃ c : Fin p→Fin l×Fin b,
      (∀ e,(c e).1∈blocks ∧ (c e).2∈heads (c e).1 (G.right e)) ∧
      (∀ e f,G.left e=G.left f→c e=c f→e=f) ∧
      (∀ e f,G.right e=G.right f→c e=c f→e=f) ∧
      ∀ x j y,j∈blocks→y∈heads j x→∃ e,G.right e=x ∧ c e=(j,y) := by
  obtain ⟨c,legal,inj,tails,cover⟩ := G.uniform_exact_lists (pooledHeads blocks heads)
    (mass blocks s) guestFit tailFull (pooled_heads_nd bn once) (pooled_heads_size s full)
  refine ⟨c,?_,inj,tails,?_⟩
  · intro e
    exact pooled_heads_mem.mp (legal e)
  · intro x j y jm ym
    exact cover x (j,y) (pooled_heads_mem.mpr ⟨jm,ym⟩)

end Prescribed
end BHPT.SmallCore.BipartiteCopies
