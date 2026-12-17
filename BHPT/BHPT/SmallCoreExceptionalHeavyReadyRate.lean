module
public import BHPT.SmallCoreExceptionalHeavyFamily

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy

/-- A fixed large-order guard for pair complexity, independent of
which heavy labels were chosen. -/
def heavyPairCutoff (budget : Nat) := (10000*(budget+1))^100

theorem heavy_pair_cutoff_pick {m B : Nat} (large : heavyPairCutoff B≤m) :
    ∃ r, r^100≤m ∧ m<(r+1)^100 ∧ 10000*(B+1)≤r := by
  obtain ⟨r,lo,hi⟩ := hundredth_bracket m
  refine ⟨r,lo,hi,?_⟩
  by_cases h : 10000*(B+1)≤r
  · exact h
  · have bad : r+1≤10000*(B+1) := by omega
    have x := Nat.pow_le_pow_left bad 100
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans x large) hi)

theorem heavy_ready_prefix_numeric {w g : Nat}
    (book : HeavyPairBook g (Fin w)) (orig : Fin g→Fin w→Nat)
    {m B : Nat} (large : heavyPairCutoff B≤m) (m0 : 0<m)
    (heavy : ∀ i x,x∈book.atGuest i→largeSite m (orig i x)=true)
    (row : ∀ i,mass (book.atGuest i) (orig i)≤B*m)
    (col : ∀ x,mass (guestAt book x) (fun i=>orig i x)≤B*m) :
    (∀ i,10000*(book.pairBan i).length≤m) ∧
    (∀ x,10000*((pairBlockedGuests book x).length*B)≤m) := by
  obtain ⟨r,lo,hi,cut⟩ := heavy_pair_cutoff_pick large
  exact physical_pair_claims book orig m0 lo hi cut heavy row col

/-- A physical room estimate may use the measured number of occupied
sources, not a loose worst-case bound from the ordinary whole-panel
program. This is vital for heavy jobs with a long old donor prefix. -/
theorem measured_cell_occupancy_room {w : Nat} {T : Tree} {E : List (Edge w)}
    {Q W C ban : List (Fin w)} {oc core gc cLoss dLoss fLoss floor : Nat}
    {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
    {tag : Fin T.order→Bool} {x r : Fin T.order}
    (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag x r)
    (selected : tag x=true) (sub : C⊆Q) (nd : C.Nodup)
    (room : floor+ban.length+(centerOccupied P C).length+cLoss≤C.length) :
    floor≤(centerChoices P x C ban).length := by
  let L := visibleNeighbors (T:=T) (old:=done.map Prod.fst) x
  have cnt : L.length≤1 := prev_nbr_single T r x _ S.doneND S.before
  have nonFixed : visibleNeighbors (T:=T) (old:=fixed) x=[] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun u h =>
      S.fixedApart selected u (visible_neighbors_iff.mp h).1 (visible_neighbors_iff.mp h).2)
  have fee : (donorContactLoss P C x).length≤cLoss := by
    rw [donor_contact_cost,visible_neighbors_append,nonFixed,List.append_nil]
    have each (u : Fin T.order) (h : u∈L) : (targetsInto E C (P.image u)).length≤cLoss := by
      have adj := visible_neighbors_iff.mp h
      have d := ((roster_split done u).mp adj.1).resolve_left
        (fun h => S.centerApart selected u (S.markerTrue u h) adj.2)
      exact Nat.le_trans (targetsInto_subLength E sub _) (S.toQ _ (S.donor u d))
    have cost := DegreeLedger.sum_map_le L _ (fun _=>cLoss) each
    change mass L _≤mass L (fun _=>cLoss) at cost
    rw [mass_const] at cost
    exact Nat.le_trans cost (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left cLoss cnt)
  apply donor_choice_bound P x C ban nd (fun _ _ _ _ _ h=>Graph.adj_complete.mpr h) floor
  omega


theorem heavy_room_from_exact_rates {w g : Nat} {T : Tree} {E : List (Edge w)}
    {Q W C : List (Fin w)} {oc core gc cLoss dLoss fLoss : Nat}
    {done : List (CoreMove T.order)} {fixed : List (Fin T.order)}
    {P : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) E) (done.map Prod.fst++fixed)}
    {tag : Fin T.order→Bool} {x r : Fin T.order}
    (S : AtStep (oc:=oc) (core:=core) (gc:=gc) (cLoss:=cLoss)
      (dLoss:=dLoss) (fLoss:=fLoss) (Q:=Q) (W:=W) done fixed P tag x r)
    (selected : tag x=true) (sub : C⊆Q) (nd : C.Nodup) (ndQ : Q.Nodup)
    (book : HeavyPairBook g (Fin w)) (i : Fin g) (orig : Fin g→Fin w→Nat)
    {m B : Nat} (big : 1000000≤m) (cut : heavyPairCutoff B≤m) (wide : m/3≤C.length)
    (heavy : ∀ i x,x∈book.atGuest i→largeSite m (orig i x)=true)
    (row : ∀ i,mass (book.atGuest i) (orig i)≤B*m)
    (col : ∀ x,mass (guestAt book x) (fun i=>orig i x)≤B*m)
    (occ : 10000*(centerOccupied P C).length≤m)
    (donor : 10000*cLoss≤m) :
    m*333/1000≤(heavyMenu book i C (centerChoices P x Q [])).length := by
  rw [heavy_menu_length_matches P x Q C [] book i ndQ nd sub]
  have third := (heavy_ready_prefix_numeric book orig cut (by omega) heavy row col).1 i
  apply measured_cell_occupancy_room S selected sub nd
  rw [List.append_nil]
  have budget := (heavy_cell_margin m C.length cLoss (centerOccupied P C).length
      (book.pairBan i).length big wide donor occ third).2
  omega

end BHPT.SmallCore.ExceptionalSelected
