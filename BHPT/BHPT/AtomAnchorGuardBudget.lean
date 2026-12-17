module
public import BHPT.AtomAnchorIncidenceDebit

@[expose] public section

namespace BHPT.AtomPrep
open PinMerge Coins Nibble
variable {g v K : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

theorem edges_at_anchor_append (L R : List (Fin v)) (u : Fin v)
    (ne : ∀ p∈L++R,p≠u) :
    edgesAtAnchor (L++R) u ne=
      edgesAtAnchor L u (fun p m => ne p (List.mem_append_left _ m))++
      edgesAtAnchor R u (fun p m => ne p (List.mem_append_right _ m)) := by
  unfold edgesAtAnchor
  simp only [List.attach_append,List.map_append,List.map_map,Function.comp_def]

theorem edges_at_anchor_congr {L M : List (Fin v)} (h : L=M) (u : Fin v)
    (l : ∀ p∈L,p≠u) (m : ∀ p∈M,p≠u) :
    edgesAtAnchor L u l=edgesAtAnchor M u m := by
  subst M
  rfl

theorem OriginalAnchorReceipt.direct_containment {T : Tree} {Q : AnchorTopology T K}
    {k : Nat} {P : AnchorPrefix Q k v} {S : AnchorGuardStock v g}
    {i : Fin g} {tags : AnchorTags v g} {hk : k<Q.newOrder.length} {oldSlots : List (Fin v)}
    {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt P S i tags hk oldSlots oldEdges charge)
    (prev : S.liveDirect.Sublist S.allLinks) :
    R.nextStock.liveDirect.Sublist R.nextStock.allLinks := by
  have split : P.earlierLabels hk=P.directLabels hk++((Q.bridge (Q.current k hk)).map P.label) := by
    simp [AnchorPrefix.earlierLabels,AnchorTopology.earlier,AnchorPrefix.directLabels]
  have d : (edgesAtAnchor (P.directLabels hk) R.site R.directNe).Sublist
      (edgesAtAnchor (P.earlierLabels hk) R.site R.earlierNe) := by
    have en : ∀ x∈P.directLabels hk++(Q.bridge (Q.current k hk)).map P.label,x≠R.site :=
      fun x m => R.earlierNe x (split.symm ▸ m)
    have e := edges_at_anchor_congr split R.site R.earlierNe en
    rw [e,edges_at_anchor_append]
    exact List.sublist_append_left ..
  exact prev.append d

theorem OriginalAnchorReceipt.charge_column {T : Tree} {Q : AnchorTopology T K}
    {k : Nat} {P : AnchorPrefix Q k v} {S : AnchorGuardStock v g}
    {i : Fin g} {tags : AnchorTags v g} {hk : k<Q.newOrder.length} {oldSlots : List (Fin v)}
    {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt P S i tags hk oldSlots oldEdges charge) (y : Fin v) :
    labelMultiplicity R.nextStock.charges y =
      labelMultiplicity S.charges y+(if R.site=y then charge else 0) := by
  change labelMultiplicity (S.charges++List.replicate charge R.site) y=_
  simp [labelMultiplicity,List.countP_append,List.countP_replicate]

theorem OriginalAnchorReceipt.charge_invariant {T : Tree} {Q : AnchorTopology T K}
    {k : Nat} {P : AnchorPrefix Q k v} {S : AnchorGuardStock v g}
    {i : Fin g} {tags : AnchorTags v g} {hk : k<Q.newOrder.length} {oldSlots : List (Fin v)}
    {oldEdges : List (Edge v)} {charge : Nat}
    (R : OriginalAnchorReceipt P S i tags hk oldSlots oldEdges charge)
    (b : Nat) (size : charge≤b)
    (prev : ∀ y,labelMultiplicity S.charges y≤S.hostCap+b) :
    ∀ y,labelMultiplicity R.nextStock.charges y≤R.nextStock.hostCap+b := by
  intro y
  rw [R.charge_column]
  change _≤S.hostCap+b
  by_cases m : R.site=y
  · subst y
    have prior := (AnchorGuardStock.rules R.allowed).2.2.2.2.2
    simp only [ite_true]
    omega
  · simpa only [ite_eq_right m,Nat.add_zero] using prev y

namespace FamilyAnchorState
theorem near_count (A : FamilyAnchorState D v O E) (good : D.Sound) (i : Fin g)
    (hk : (A.A i).1<(D i).newOrder.length) :
    ((A.A i).2.predecessorGuard hk).length≤(D i).skeleton.length+6 := by
  let a := (D i).current (A.A i).1 hk
  have e := (good i).earlierSmall a
  have small (p : Fin (F i).order) : ((D i).direct p).length≤2 := by
    have t := (good i).earlierSmall p
    simp only [AnchorTopology.earlier,List.length_append] at t
    omega
  have f := flatMap_length_bound ((D i).earlier a) (D i).direct 2 (fun x _ => small x)
  have sf : (((D i).skeleton.filter (fun p => decide (p∉(D i).hubs))).length)≤(D i).skeleton.length :=
    List.length_filter_le ..
  unfold AnchorPrefix.predecessorGuard
  simp only [List.length_append,List.length_map,AnchorPrefix.earlierLabels]
  dsimp [a] at e f
  omega

theorem full_guard_bound (A : FamilyAnchorState D v O E) (good : D.Sound) (i : Fin g)
    (hk : (A.A i).1<(D i).newOrder.length)
    (Δ pairB dirB hostB : Nat)
    (deg : ∀ x,(rosterIncidence A.S.fixedHubs x).length≤Δ) (pc : 0<A.S.pairCap) (hc : 0<A.S.hostCap)
    (pair : ∀ x,(oldNeighbors A.S.allLinks x).length≤pairB*A.S.pairCap)
    (direct : ∀ x,(oldNeighbors A.S.liveDirect x).length≤dirB)
    (all : A.S.charges.length≤hostB*A.S.hostCap) :
    (A.S.targets i ((A.A i).2.predecessorGuard hk) ((A.A i).2.earlierLabels hk)
      ((A.A i).2.directLabels hk)).length≤
      (D i).newOrder.length+((D i).skeleton.length+7)*(Δ+1)^A.S.radius+
      2*pairB+2*dirB+hostB := by
  have r := (good i).earlierSmall ((D i).current (A.A i).1 hk)
  have d : ((A.A i).2.directLabels hk).length≤2 := by
    simp only [AnchorTopology.earlier,List.length_append] at r
    change (((D i).direct ((D i).current (A.A i).1 hk)).map (A.A i).2.label).length≤2
    rw [List.length_map]
    omega
  have e : ((A.A i).2.earlierLabels hk).length≤2 := by simpa [AnchorPrefix.earlierLabels] using r
  have a := A.S.target_count i ((A.A i).2.predecessorGuard hk) ((A.A i).2.earlierLabels hk)
    ((A.A i).2.directLabels hk) Δ pairB dirB hostB deg pc hc
    (fun x _ => pair x) (fun x _ => direct x) all
  have n := Nat.add_le_add_right (A.near_count good i hk) 1
  rw [A.slotCount i] at a
  exact Nat.le_trans a (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (A.bounded i) (Nat.mul_le_mul_right _ n))
      (Nat.mul_le_mul_right _ e)) (Nat.mul_le_mul_right _ d)) _)

end FamilyAnchorState
end BHPT.AtomPrep
