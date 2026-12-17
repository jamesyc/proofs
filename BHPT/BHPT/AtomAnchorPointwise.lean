module
public import BHPT.AtomAnchorPhysical
public import BHPT.AtomReveal

@[expose] public section

/-! All positive native choices, not just one chosen location.
This is necessary for the exposure and martingale estimates to
speak about executions that really pay the original forest. -/
namespace BHPT.AtomPrep

open PinMerge Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

namespace FamilyAnchorState

structure AnchorRow (P : FamilyAnchorState D v O E) (i : Fin g)
    (hk : (P.A i).1<(D i).newOrder.length) (p : Rat) where
  tags : AnchorTags v g
  charge : Nat
  total : anchorSum (P.S.law tags i ((P.A i).2.predecessorGuard hk)
    ((P.A i).2.earlierLabels hk) ((P.A i).2.directLabels hk))=1
  bounds : ∀ y,
    0≤P.S.law tags i ((P.A i).2.predecessorGuard hk) ((P.A i).2.earlierLabels hk) ((P.A i).2.directLabels hk) y ∧
    P.S.law tags i ((P.A i).2.predecessorGuard hk) ((P.A i).2.earlierLabels hk) ((P.A i).2.directLabels hk) y≤p
  paid : ∀ y,0<P.S.law tags i ((P.A i).2.predecessorGuard hk)
    ((P.A i).2.earlierLabels hk) ((P.A i).2.directLabels hk) y→
    {R : OriginalAnchorReceipt (P.A i).2 P.S i tags hk (O i) E charge // R.site=y}

abbrev AnchorRow.mass {P : FamilyAnchorState D v O E} {i hk p} (R : P.AnchorRow i hk p) :=
  P.S.law R.tags i ((P.A i).2.predecessorGuard hk)
    ((P.A i).2.earlierLabels hk) ((P.A i).2.directLabels hk)

noncomputable def all_positive_receipts (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) (hk : (P.A i).1<(D i).newOrder.length) (tag : AnchorTags v g)
    (C ε : Rat) (bounds : tag.Bounded C) (v0 : 0<v)
    (full : Box (anchorSum (tag.raw i ((P.A i).2.directLabels hk))-(v:Rat)) (ε*(v:Rat)))
    (fit : ε*(v:Rat)+((P.S.targets i ((P.A i).2.predecessorGuard hk) ((P.A i).2.earlierLabels hk)
      ((P.A i).2.directLabels hk)).length:Rat)*C^4≤(v:Rat)/2)
    (oldSlotZero : ∀ y∈O i,tag.slot i y=0)
    (oldDirectZero : ∀ x∈(P.A i).2.directLabels hk,∀ y,∀ (d : x≠y),
      Edge.ofDistinct x y d∈E→tag.direct x y=0) (charge : Nat) :
    P.AnchorRow i hk (2*C^4/(v:Rat)) := by
  let A := (P.A i).2
  let near := A.predecessorGuard hk
  let L := A.earlierLabels hk
  let J := A.directLabels hk
  have r := (good i).earlierSmall ((D i).current (P.A i).1 hk)
  have two : J.length≤2 := by
    simp only [AnchorTopology.earlier,List.length_append] at r
    change (((D i).direct ((D i).current (P.A i).1 hk)).map A.label).length≤2
    rw [List.length_map]
    omega
  have lnear := A.earlier_in_guard hk
  have jne := (A.direct_in_earlier hk).trans lnear
  have h := P.S.actual_law tag i near L J C ε bounds v0 two full fit (O i) E oldSlotZero oldDirectZero jne
  refine ⟨tag,charge,h.1,h.2.1,?_⟩
  intro u pos
  obtain ⟨allowed,oldFree,newFree,neq⟩ := h.2.2.1 u pos
  have fresh : u∉A.placedLabels := by
    intro m
    rcases List.mem_append.mp (A.placed_from_slot_banks _ _ (P.oldCover i) (P.newCover i) m) with old|new
    · exact oldFree old
    · exact newFree new
  have e (x : Fin v) (m : x∈J) (d : x≠u) : Edge.ofDistinct x u d∉E := by
    obtain ⟨n,b⟩ := neq x m
    exact fun q => b (List.mem_append_left _ q)
  have nd := A.earlier_labels_nodup (good i) hk
  have dnd : J.Nodup := by
    have p := List.nodup_append.mp (show (J++((D i).bridge ((D i).current (P.A i).1 hk)).map A.label).Nodup by
      simpa only [J,AnchorPrefix.directLabels,AnchorPrefix.earlierLabels,AnchorTopology.earlier,List.map_append] using nd)
    exact p.1
  have existsPay :
      ∃ R : OriginalAnchorReceipt A P.S i tag hk (O i) E charge,R.site=u := by
    obtain ⟨en,dn,stockS,_,stockE,_,_,_⟩ :=
      P.S.take_paid_step i u near L J lnear jne allowed dnd (O i) E (P.slots i) P.edges oldFree e charge
    exact ⟨⟨u,pos,allowed,fresh,en,dn,stockS,stockE,
      P.S.pair_cap_preserved i u near L J allowed nd en P.pair⟩,rfl⟩
  exact ⟨Classical.choose existsPay,Classical.choose_spec existsPay⟩

theorem AnchorRow.positive_some {P : FamilyAnchorState D v O E} {i hk p} (R : P.AnchorRow i hk p) :
    ∃ u,0<R.mass u := by
  by_cases yes : ∃ u,0<R.mass u
  · exact yes
  · have h := rat_sum_map_le (List.finRange v) R.mass (fun _ => 0)
        (fun x _ => Rat.not_lt.mp (fun q => yes ⟨x,q⟩))
    change anchorSum R.mass≤_ at h
    rw [R.total,rat_sum_const,Rat.mul_zero] at h
    exact False.elim ((by decide : ¬(1:Rat)≤0) h)

theorem AnchorRow.positive_bound {P : FamilyAnchorState D v O E} {i hk p} (R : P.AnchorRow i hk p) :
    0<p := by
  obtain ⟨u,hu⟩ := R.positive_some
  have h := (R.bounds u).2
  grind

/-- One executable state, carrying both disjoint physical payment
and repeated logical occurrences with their original identities. -/
structure NativeAnchorState (D : AtomDecomposition F K) (v : Nat)
    (O : Fin g→List (Fin v)) (E : List (Edge v)) where
  cur : FamilyAnchorState D v O E
  links : cur.LinkHistory
  physical : cur.PhysicalHistory

def NativeAnchorState.next (A : NativeAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {hk p} (R : A.cur.AnchorRow i hk p) (u : Fin v) (pos : 0<R.mass u) :
    NativeAnchorState D v O E :=
  ⟨A.cur.advance good i (R.paid u pos).val,A.links.advance good i (R.paid u pos).val,
    A.physical.advance good i (R.paid u pos).val⟩

theorem NativeAnchorState.next_image (A : NativeAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {hk p} (R : A.cur.AnchorRow i hk p) (u : Fin v) (pos : 0<R.mass u) :
    (A.next good i R u pos).cur.label i ((D i).current (A.cur.A i).1 hk)=u :=
  (A.cur.next_label good i (R.paid u pos).val).trans (R.paid u pos).property

def NativeAnchorState.install (A : NativeAnchorState D v O E) (good : D.Sound)
    (done : A.cur.done) : D.Installed v :=
  A.physical.install good done

theorem NativeAnchorState.native_boundary (A : NativeAnchorState D v O E) (good : D.Sound)
    (done : A.cur.done) (cap : D.NonhubCap A.cur.S.pairCap) :
    BulkBoundaryCap (A.install good done).templates A.cur.S.pairCap :=
  A.links.bulk_cap done (A.install good done) rfl cap

end FamilyAnchorState
end BHPT.AtomPrep
