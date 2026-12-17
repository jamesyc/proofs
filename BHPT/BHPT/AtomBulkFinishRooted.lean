module
public import BHPT.AtomBulkFinishChain
public import BHPT.AtomBulkFinishPriced

@[expose] public section

/-! # Rooted priors from actual ordinary templates

The arborescence is that of the residual guest component, not of an
abstract test pattern.  A prescribed boundary uses the forward child
kernel at its fixed primary label.  Averaging over that label recovers
the same unconditioned edge law for every internal edge.  A second
boundary, when present, changes a color factor, never this prior.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern
variable {v g c K : Nat} {p α ρ : Rat} {E : EdgeLaw v} {S : AtomTemplate v g}

namespace RootedBulk

variable (R : RootedBulk S) (B : TrialBounds E p)

def stem (x : Nat) := if x+1<S.free then R.parent x else S.free

theorem stemOrder : GoesUp R.stem S.free := by
  intro i l
  unfold stem
  by_cases q : i+1<S.free
  · rw [ite_eq_left q]
    exact ⟨(R.order i q).1,Nat.le_of_lt (R.order i q).2⟩
  · rw [ite_eq_right q]
    exact ⟨l,Nat.le_refl _⟩

def trunk : BulkChain B true R.stem S.free :=
  BulkChain.create B true _ _ R.stemOrder

theorem bareOrder : GoesUp R.parent (S.free-1) := by
  intro i l
  obtain ⟨a,t⟩ := R.order i (by omega)
  exact ⟨a,by omega⟩

def bare : BulkChain B true R.parent (S.free-1) :=
  BulkChain.create B true _ _ R.bareOrder

def atAnchor (u : Fin v) : List (RevealStep v p) :=
  if 0<S.fixed then (R.trunk B).conditional u else (R.bare B).tree.steps

def start (v0 : 0<v) : Fin v :=
  if a : 0<S.fixed then S.anchor (R.primaryIndex a) else ⟨0,v0⟩

def actualSteps : List (RevealStep v p) := R.atAnchor B (R.start B.order_pos)

theorem atAnchor_size (l : 0<S.free) (u : Fin v) : (R.atAnchor B u).length=S.free := by
  unfold atAnchor
  split
  · exact (R.trunk B).conditional_size _
  · rw [(R.bare B).all_size];omega

theorem actual_length (l : 0<S.free) : (R.actualSteps B).length=S.free :=
  R.atAnchor_size B l _

theorem inside_index {t : LocalEdge S} (m : t∈S.graph.edges) (h : t.high.val<S.free) :
    t.low.val+1<S.free ∧ R.stem t.low.val=t.high.val := by
  have l : t.low.val<t.high.val := t.property
  have j : t.low.val+1<S.free := by omega
  exact ⟨j,by rw [stem,ite_eq_left j,R.internal t m h]⟩

theorem first_kernel (a : 0<S.fixed) (i : Nat) (first : i+1=S.free) (y u : Fin v) :
    price (R.atAnchor B u) (single S.free i y) = E.forward u y := by
  rw [atAnchor,ite_eq_left a]
  exact (R.trunk B).root_child i (by omega) (by rw [stem,ite_eq_right (by omega)]) y u

theorem primary_kernel (a : 0<S.fixed) (y : Fin v) :
    price (R.actualSteps B) (single S.free (R.firstEdge a).low.val y)=
      E.forward (S.anchor (R.primaryIndex a)) y := by
  obtain ⟨m,h,_⟩ := R.first_ok a
  rw [actualSteps,start,dite_eq_left a]
  exact R.first_kernel B a _ (R.root _ m h) _ _

theorem source_pair (a : 0<S.fixed) (i : Nat) (first : i+1=S.free) (y u : Fin v) :
    E.onHost u * price (R.atAnchor B u) (single S.free i y)=
      E.joint (u,y)/((v:Rat)*(v:Rat)) := by
  rw [R.first_kernel B a _ first,forward_pair_probability]

theorem bare_price (a : S.fixed=0) (x : Fin S.free) (y : Fin v) :
    price (R.actualSteps B) (single S.free x.val y)=
      (E.orient ((R.bare B).sense x.val)).onHost y := by
  have ok : S.free-1+1=S.free := by have w := x.isLt;omega
  have e := (R.bare B).slot x.val (by omega) y
  rw [ok] at e
  rw [actualSteps,atAnchor,ite_eq_right (by omega)]
  exact e

def polarity (i : Nat) : Bool :=
  if 0<S.fixed then (R.trunk B).sense i else (R.bare B).sense i

theorem average_single (x : Fin S.free) (y : Fin v) :
    ((List.finRange v).map fun u =>
      E.onHost u * price (R.atAnchor B u) (single S.free x.val y)).sum =
        (E.orient (R.polarity B x.val)).onHost y := by
  by_cases h : 0<S.fixed
  · simp only [polarity,atAnchor,ite_eq_left h]
    exact (R.trunk B).average_slot _ x.isLt y
  · have q := R.bare_price B (by omega) x y
    rw [actualSteps,atAnchor,ite_eq_right h] at q
    simp only [polarity,atAnchor,ite_eq_right h,q]
    rw [show ∀ y : Rat, ((List.finRange v).map fun u => E.onHost u*y).sum=y from by
      intro y
      simp only [Rat.mul_comm _ y,rat_sum_map_scale,marginal_normalized E B.order_pos,Rat.mul_one]]

theorem average_inner (t : LocalEdge S) (m : t∈S.graph.edges) (h : t.high.val<S.free) :
    ∃ f, ∀ y z, ((List.finRange v).map fun u => E.onHost u *
      price (R.atAnchor B u) (double S.free t.low.val t.high.val y z)).sum =
        (E.orient f).joint (z,y)/((v:Rat)*(v:Rat)) := by
  have l : t.low.val<t.high.val := t.property
  obtain ⟨small,eq⟩ := R.inside_index m h
  by_cases a : 0<S.fixed
  · obtain ⟨b,mem,_⟩ := (R.trunk B).arcs t.low.val (by omega)
    refine ⟨b,fun y z => ?_⟩
    simp only [atAnchor,ite_eq_left a]
    have q := (R.trunk B).tree.adjacent _ mem z y
    dsimp only at q
    rw [(R.trunk B).all_size,eq] at q
    refine Eq.trans ((R.trunk B).average _ (double_size _ _ _ y z l h).1) ?_
    rw [extend_two _ _ _ _ _ l h]
    exact q
  · obtain ⟨b,mem,_⟩ := (R.bare B).arcs t.low.val (by omega)
    refine ⟨b,fun y z => ?_⟩
    have q := (R.bare B).tree.adjacent _ mem z y
    dsimp only at q
    rw [(R.bare B).all_size,show S.free-1+1=S.free by omega,←R.internal t m h] at q
    simp only [atAnchor,ite_eq_right a,q,Rat.mul_comm (E.onHost _),
      rat_sum_map_scale,marginal_normalized E B.order_pos,Rat.mul_one]

end RootedBulk
end BHPT.AtomPrep
