module
public import BHPT.SmallCoreFrontPrices

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}

open Assisted

/-- Exactly the original exceptional guests and the leftover passive
panel. The remainder of the construction uses no schedule-specific
data about the peel, assisted axes, or selected and spread sites. -/
structure DebrisLedger (Z : Layout G F D n R δ β p qual)
    (r : RosterSource F G) (d k : Nat) where
  O : List (LeafGroup F (m+1+p))
  E : List (Edge (m+1+p))
  pool : Graph (m+1+p)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits E
  panel : ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) E).edges ↔ e∈pool.edges
  rows : PassiveRows pool p
  names : (O.flatMap LeafGroup.ids).Perm (Z.roster.debris.flatMap r.bin)
  old : (E.map Subtype.val).Perm ((O.flatMap LeafGroup.old).map Subtype.val)
  limit : Front.Boundary Z O d k

theorem payment_orientation (e : Edge w) : Orientation.name (e.low,e.high)=e.val := by
  rw [Orientation.name,ite_eq_left (show e.low.val≤e.high.val from Nat.le_of_lt e.property)]
  rfl

namespace DebrisLedger
variable {r : RosterSource F G} {d k : Nat} (J : Z.DebrisLedger r d k)

theorem inner : Party.Inner Z J.E := by
  intro e em
  have hit := J.old.mem_iff.mp (List.mem_map_of_mem em)
  rw [List.map_flatMap] at hit
  obtain ⟨b,bm,h⟩ := List.mem_flatMap.mp hit
  have both := b.old_contact (x:=e.low) (y:=e.high)
    (by rw [payment_orientation];exact h)
  exact ⟨J.limit.outside _ bm both.1,J.limit.outside _ bm both.2⟩

theorem splice (P : List (Z.Party t)) (e : Edge (m+1+p)) :
    e∈(debitForest (cliqueZone Z.exceptionAndPassive) (J.E++Party.spent P)).edges ↔
      e∈J.pool.edges := by
  rw [←J.panel,mem_debitForest,mem_debitForest,List.mem_append]
  constructor
  · exact fun h => ⟨h.1,fun v => h.2 (.inl v)⟩
  rintro ⟨h,w⟩
  refine ⟨h,fun v => ?_⟩
  have inside : e.low∈Z.exceptionalLabels := (clique_iff_onPanel.mp h).1
  obtain ⟨a,_,ad⟩ := List.mem_flatMap.mp (v.resolve_left w)
  have low := (a.b.old_contact (x:=e.low) (y:=e.high)
    (by rw [payment_orientation];exact List.mem_map_of_mem ad)).1
  rcases a.range _ low with b|⟨s,l⟩
  · exact Party.donor_apart b (List.mem_append_left _ inside)
  exact Z.exceptional_outside_primary inside (List.mem_map.mpr ⟨_,s,l.symm⟩)

end DebrisLedger

/-- This is a literal partition of the original IDs, not a cover of
possibly overlapping bins. In the far case there are no free extras. -/
structure PartyQueue (Z : Layout G F D n R δ β p qual)
    (r : RosterSource F G) (M : List (Fin g)) (t k : Nat) where
  list : List (Fin g)
  all : (M++list++Z.roster.debris.flatMap r.bin).Perm (Z.specialRoster r)
  core : ∀ i∈list,(F i).coreCount≤t
  seats : ∀ i∈list,tall F n i=true → slot F m i∈excluded F m D
  extras : ∀ i∈list,slot F m i∉excluded F m D→k≤n
  pivots : ∀ x∈excluded F m D,(∃ i∈M,slot F m i=x) ∨
    (∃ i∈list,slot F m i=x ∧ tall F n i=true)
  room : 2+5*t+101*list.length+Regular.width n R≤Z.dedicatedLabels.length

namespace PartyQueue
variable {r : RosterSource F G} {k d : Nat} {M : List (Fin g)} (A : Z.PartyQueue r M t k)

theorem unique : (M++A.list).Nodup :=
  (List.nodup_append.mp (A.all.nodup_iff.mpr
    (List.nodup_append.mp (Z.special_donor_unique r)).2.1)).1

theorem prepare (J : Z.DebrisLedger r d k) (input : SortedInput F n m)
    (n0 : 0<n) (t0 : 0<t) :
    ∃ P : List (Z.Party t),(P.map Party.i).Perm A.list ∧ Nonempty (Party.March Z J.E P) :=
  Party.march_all J.run J.inner input n0 t0 A.list (List.nodup_append.mp A.unique).2.1
    A.seats A.core A.room

end PartyQueue
end BHPT.SmallCore.Regular.Layout
