module
public import BHPT.SmallCorePartySplit
public import BHPT.SmallCoreCourtReceipts

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}


variable (Z) in
/-- The three sources of special leaves. The early debit of the
exceptional guests is followed by the disjoint partner run, then by
the true native giant placements. -/
structure Front (spare t : Nat) where
  O : List (LeafGroup F (m+1+p))
  P : List (Z.Party t)
  Y : List (Z.Crown spare)
  outside : ∀ b∈O,b.poses ⊆ Z.outerLabels
  origin : (Y.map Crown.guest++P.map Party.i).Nodup
  giants : ∀ c∈Y,c.rich ∧ ∀ y∈c.group.tails,y=c.center
  separate : Y.Pairwise Crown.Compatible
  stock : ∀ x∈excluded F m D,
    (∃ i∈Y.map Crown.guest,slot F m i=x) ∨ (∃ i∈P.map Party.i,slot F m i=x ∧ tall F n i=true)

namespace Front
variable (J : Z.Front spare t)

abbrev roster := J.Y.map Crown.guest++J.P.map Party.i++J.O.flatMap LeafGroup.ids

private theorem crown_names (L : List (Z.Crown spare)) :
    L.flatMap (fun c => c.group.ids)=L.map Crown.guest := by
  induction L with
  | nil => rfl
  | cons c l ih => rw [List.flatMap_cons,ih];rfl

theorem crowns_distinct :
    ((J.Y++Party.seats J.P spare).map Crown.guest).Nodup := by
  rw [List.map_append]
  have eq := (Party.split J.P spare).flatMap_right LeafGroup.ids
  rw [Party.names,List.flatMap_append,List.flatMap_map] at eq
  rw [crown_names] at eq
  have all := (eq.append_left (J.Y.map Crown.guest)).nodup_iff.mpr J.origin
  rw [←List.append_assoc] at all
  exact (List.nodup_append.mp all).1

theorem funded (x) (xm : x∈excluded F m D) :
    ∃ c∈J.Y++Party.seats J.P spare,c.key=x ∧ c.rich := by
  rcases J.stock x xm with ⟨i,h,e⟩|⟨i,h,e,u⟩
  · obtain ⟨c,cm,rfl⟩ := List.mem_map.mp h
    exact ⟨c,List.mem_append_left _ cm,e,(J.giants _ cm).1⟩
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp h
  obtain ⟨c,cm,k,w⟩ := Party.primary_paid J.P spare ⟨a,am,e,u⟩ xm
  exact ⟨c,List.mem_append_right _ cm,k,w⟩

def court : Z.Court spare where
  seats := J.Y++Party.seats J.P spare
  sides := Party.freeGroups J.P++J.O
  nd := J.crowns_distinct
  stock := J.funded
  sep := by
    refine List.pairwise_append.mpr ⟨J.separate,Party.sep _ _,?_⟩
    intro _ _ d dm _ y _ ym
    obtain ⟨a,_,s,rfl⟩ := (Party.mem_seats J.P).mp dm
    exact List.not_mem_nil ((a.seat_no_bans s) ▸ ym)
  off := by
    intro b bm y ym
    rcases List.mem_append.mp bm with f|o
    · obtain ⟨a,_,s,rfl⟩ := (Party.mem_free J.P).mp f
      exact Z.dedicated_outside_primary (a.free s ym)
    exact fun u => Z.primary_outside_outer u (J.outside _ o ym)

theorem groups : J.court.groups.Perm
    (J.Y.map Crown.group++(J.P.map Party.b++J.O)) := by
  change (((J.Y++Party.seats J.P spare).map Crown.group)++
    (Party.freeGroups J.P++J.O)).Perm _
  rw [List.map_append,List.append_assoc,←List.append_assoc _ _ J.O]
  exact ((Party.split J.P spare).append_right _).append_left _

theorem names : (J.court.groups.flatMap LeafGroup.ids).Perm J.roster := by
  have eq := J.groups.flatMap_right LeafGroup.ids
  have e : ((J.Y.map Crown.group++(J.P.map Party.b++J.O)).flatMap LeafGroup.ids)=J.roster := by
    rw [List.flatMap_append,List.flatMap_append,Party.names,List.flatMap_map,crown_names,←List.append_assoc]
  exact e ▸ eq

theorem paid :
    ((J.O.flatMap LeafGroup.old++Party.spent J.P)++J.Y.flatMap (fun c => c.group.old)).Perm
      (J.court.groups.flatMap LeafGroup.old) := by
  apply List.Perm.trans _ (J.groups.flatMap_right LeafGroup.old).symm
  rw [List.flatMap_append,List.flatMap_append,List.flatMap_map,List.flatMap_map]
  exact List.perm_append_comm.trans (List.perm_append_comm.append_left _)

end Front
end BHPT.SmallCore.Regular.Layout
