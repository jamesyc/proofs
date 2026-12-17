module
public import BHPT.AtomBulkFinishCondition
public import BHPT.AtomDecompJroot

@[expose] public section

/-! # Alternating laws on the concrete descending forest

The number of later ordinary vertices (or the fixed anchor) is
interpreted literally in the reverse reveal order. Every interior
edge is assigned the joint law of its actual parent and child;
the last parent, if prescribed, is conditioned rather than resampled.
-/
namespace BHPT.AtomPrep
open Binary Coins Nibble BulkPattern
variable {v g n : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
  {B : TrialBounds E p} {b : Bool} {π : Nat→Nat}

def GoesUp (π : Nat→Nat) (n : Nat) : Prop :=
  ∀ i,i<n→i<π i ∧ π i≤n

structure BulkChain (B : TrialBounds E p) (b : Bool) (π : Nat→Nat) (n : Nat) where
  tree : BulkGrowth E p
  layers : List (RevealStep v p)
  size : layers.length=n
  steps : tree.steps=layers++[firstTrial (E.orient b) B.order_pos p (B.point b)]
  root : tree.side[n]?=some b
  arcs : ∀ i,i<n→∃ t,(i,π i,t)∈tree.arcs ∧ (π i=n→t=b)

namespace BulkChain

def push (π : Nat→Nat) (ordered : GoesUp π (n+1))
    (W : BulkChain B b (fun i => π (i+1)-1) n) : BulkChain B b π (n+1) := by
    let up : Nat→Nat := fun i => π (i+1)-1
    have size : W.tree.side.length=n+1 := by
      rw [←W.tree.size,W.steps,List.length_append,List.length_singleton,W.size]
    have first := ordered 0 (by omega)
    let x : Fin W.tree.side.length := ⟨π 0-1,by omega⟩
    let next := childKernel E B W.tree.side[x.val] x.val
    refine ⟨W.tree.extend B x,next::W.layers,congrArg Nat.succ W.size,?_,?_,?_⟩
    · change next::W.tree.steps=next::(W.layers++_)
      rw [W.steps]
    · exact W.root
    · intro i k
      cases i with
      | zero =>
        have j : π 0=x.val+1 := by change π 0=π 0-1+1;omega
        refine ⟨W.tree.side[x.val],?_,?_⟩
        · exact List.mem_cons.mpr (.inl (congrArg (fun a => (0,a,W.tree.side[x.val])) j))
        · intro eq
          have q : W.tree.side[x.val]?=some b :=
            (congrArg (fun i => W.tree.side[i]?) (show x.val=n by omega)).trans W.root
          rw [List.getElem?_eq_getElem x.isLt] at q
          exact Option.some.inj q
      | succ i =>
        obtain ⟨t,l,m⟩ := W.arcs i (Nat.lt_of_succ_lt_succ k)
        change (i,up i,t)∈W.tree.arcs at l
        change up i=n→t=b at m
        have r := ordered (i+1) k
        have j : π (i+1)=up i+1 := by unfold up;omega
        refine ⟨t,?_,fun z => m (by omega)⟩
        rw [j]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,l,rfl⟩)

def create (B : TrialBounds E p) (b : Bool) :
    (n : Nat)→(π : Nat→Nat)→GoesUp π n→BulkChain B b π n
  | 0,_,_ => ⟨BulkGrowth.root B b,[],rfl,rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | n+1,π,ordered => by
    let up : Nat→Nat := fun i => π (i+1)-1
    have h : GoesUp up n := by
      intro i k
      have t := ordered (i+1) (by omega)
      unfold up
      omega
    exact push π ordered (create B b n up h)

variable (U : BulkChain B b π n)

theorem all_size : U.tree.steps.length=n+1 := by
  rw [U.steps,List.length_append,U.size,List.length_singleton]

theorem side_size : U.tree.side.length=n+1 := U.tree.size.symm.trans U.all_size

def sense (i : Nat) := U.tree.side[i]?.getD false

theorem slot (i : Nat) (k : i≤n) (y : Fin v) :
    price U.tree.steps (single (n+1) i y) = (E.orient (U.sense i)).onHost y := by
  have h : i<U.tree.side.length := by rw [U.side_size];omega
  have z := U.tree.slot ⟨i,h⟩ y
  rw [U.all_size] at z
  rw [sense,List.getElem?_eq_getElem h]
  exact z

theorem internal (i : Nat) (k : i<n) (y z : Fin v) :
    ∃ t, price U.tree.steps (double (n+1) i (π i) y z) =
      (E.orient t).joint (z,y)/((v:Rat)*(v:Rat)) := by
  obtain ⟨t,m,_⟩ := U.arcs i k
  have a := U.tree.adjacent _ m z y
  rw [U.all_size] at a
  exact ⟨t,a⟩

def conditional (u : Fin v) := behindRoot U.layers u

theorem conditional_size (u : Fin v) : (U.conditional u).length=n :=
  (behind_size U.layers u).trans U.size

theorem average (H : BulkPattern v) (l : H.length=n) :
    ((List.finRange v).map fun u =>
      (E.orient b).onHost u * price (U.conditional u) H).sum =
        price U.tree.steps (H++[none]) := by
  rw [U.steps]
  exact price_average U.layers (firstTrial (E.orient b) B.order_pos p (B.point b)) H (l.trans U.size.symm)

theorem average_slot (i : Nat) (k : i<n) (y : Fin v) :
    ((List.finRange v).map fun u =>
      (E.orient b).onHost u*price (U.conditional u) (single n i y)).sum =
        (E.orient (U.sense i)).onHost y := by
  rw [U.average _ (single_size _ _ y k).1,extend_one _ _ _ k]
  exact U.slot _ (Nat.le_of_lt k) _

theorem average_internal (i : Nat) (j : i<π i) (k : π i<n) (y z : Fin v) :
    ∃ t, ((List.finRange v).map fun u =>
      (E.orient b).onHost u*price (U.conditional u) (double n i (π i) y z)).sum =
        (E.orient t).joint (z,y)/((v:Rat)*(v:Rat)) := by
  rw [U.average _ (double_size _ _ _ _ _ j k).1,extend_two _ _ _ _ _ j k]
  exact U.internal _ (Nat.lt_trans j k) _ _

/-- This is the normalized primary-edge joint probability with no
summation over its fixed endpoint. -/
theorem root_joint (i : Nat) (k : i<n) (last : π i=n) (y u : Fin v) :
    (E.orient b).onHost u*price (U.conditional u) (single n i y)=
        (E.orient b).joint (u,y)/((v:Rat)*(v:Rat)) := by
  obtain ⟨t,m,eq⟩ := U.arcs i k
  have h := U.tree.adjacent _ m u y
  change price U.tree.steps (double U.tree.steps.length i (π i) y u)=
    (E.orient t).joint (u,y)/_ at h
  rw [U.all_size,last,eq last,←extend_pinned _ _ _ _ k,U.steps] at h
  exact (price_specified U.layers (firstTrial (E.orient b) B.order_pos p (B.point b)) _ ((single_size n i y k).1.trans U.size.symm) u).trans h

theorem root_child (i : Nat) (k : i<n) (last : π i=n) (y u : Fin v) :
    price (U.conditional u) (single n i y)=(E.orient b).forward u y := by
  have a := U.root_joint i k last y u
  rw [←forward_pair_probability] at a
  have pos : 0<(E.orient b).onHost u := Rat.mul_pos ((E.orient b).first_pos _)
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr B.order_pos))
  have e := congrArg (fun z => ((E.orient b).onHost u)⁻¹*z) a
  rwa [←Rat.mul_assoc,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),
    Rat.one_mul,Rat.one_mul] at e

end BulkChain
end BHPT.AtomPrep
