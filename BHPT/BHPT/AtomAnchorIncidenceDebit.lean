module
public import BHPT.AtomAnchorLinkOrigin

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

def hostMark (P : FamilyAnchorState D v O E) (x : Fin v) (i : Fin g) (a : Fin (F i).order) : Nat :=
  if a∈(D i).placedIDs (P.A i).1 ∧ x=P.label i a then 1 else 0

def linkDebit (P : FamilyAnchorState D v O E) (x : Fin v) : Nat :=
  Series fun i => ((D i).anchors.map (fun a => (D i).linkDegree a*P.hostMark x i a)).sum

def linkCost (P : FamilyAnchorState D v O E) (x : Fin v) (b : AnchorPair F) : Nat :=
  P.hostMark x b.1 b.2.1+P.hostMark x b.1 b.2.2

private def endpointHits (z : Fin v) (e : Edge v) : Nat :=
  (if z=e.low then 1 else 0)+(if z=e.high then 1 else 0)

private theorem physical_hits (L : List (Edge v)) (z : Fin v) :
    (oldNeighbors L z).length=(L.map (endpointHits z)).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have ne := e.low_ne_high
    by_cases h : z=e.low
    · subst z
      have step : oldNeighbors (e::L) e.low=e.high::oldNeighbors L e.low := by simp [oldNeighbors]
      rw [step,List.length_cons,ih]
      simp [endpointHits,ne,Nat.add_comm]
    · by_cases k : z=e.high
      · subst z
        have step : oldNeighbors (e::L) e.high=e.low::oldNeighbors L e.high := by simp [oldNeighbors,ne.symm]
        rw [step,List.length_cons,ih]
        simp [endpointHits,ne.symm,Nat.add_comm]
      · simpa [oldNeighbors,endpointHits,h,k] using ih

private theorem physical_hits_name {e : Edge v} (z a b : Fin v)
    (h : e.val=Orientation.name (a,b)) :
    endpointHits z e=(if z=a then 1 else 0)+(if z=b then 1 else 0) := by
  unfold Orientation.name at h
  split at h
  · have l : e.low=a := congrArg Prod.fst h
    have r : e.high=b := congrArg Prod.snd h
    simp only [endpointHits,l,r]
  · have l : e.low=b := congrArg Prod.fst h
    have r : e.high=a := congrArg Prod.snd h
    simp only [endpointHits,l,r,Nat.add_comm]

private theorem nat_finish_capped_sum (L : List α) (f : α→Nat) (k : Nat) :
    ((L.take k).map f).sum≤(L.map f).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    cases k with
    | zero => simp
    | succ k => simpa only [List.take_succ_cons,List.map_cons,List.sum_cons] using
        Nat.add_le_add_left (ih k) (f a)

private theorem nat_sum_flatMap (L : List α) (X : α→List β) (f : β→Nat) :
    ((L.flatMap X).map f).sum=(L.map (fun a => ((X a).map f).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem LinkHistory.prior_degree_debit {P : FamilyAnchorState D v O E}
    {H : P.LinkHistory} (ok : H.Original) (good : D.Sound) (x : Fin v) :
    (oldNeighbors P.S.allLinks x).length≤P.linkDebit x := by
  rw [physical_hits,←H.exact,List.map_map]
  have correct (u : AnchorPair F×Edge v) (m : u∈H.book) :
      (endpointHits x ∘ Prod.snd) u=(P.linkCost x ∘ Prod.fst) u := by
    have h := ok.names u m
    have wrap := P.allowed_act good h.1
    have e := physical_hits_name x _ _ h.2
    simpa only [Function.comp_apply,linkCost,hostMark,and_iff_right wrap.1,and_iff_right wrap.2,
      Nat.add_comm] using e
  rw [List.map_congr_left correct,←List.map_map]
  have perm := ((H.original_perm ok good).map (P.linkCost x)).sum_nat
  rw [perm]
  unfold chronologicalLinks linkDebit
  rw [nat_sum_flatMap,Orientation.series_map]
  apply DegreeLedger.sum_map_le
  intro i _
  let f (a : Fin (F i).order) := (((D i).earlier a).map
    (fun p => P.hostMark x i a+P.hostMark x i p)).sum
  rw [nat_sum_flatMap]
  simp only [List.map_map,Function.comp_def,linkCost]
  change (((D i).newOrder.take (P.A i).1).map f).sum≤_
  rw [(good i).charged (P.hostMark x i)]
  exact nat_finish_capped_sum _ f _

theorem LinkHistory.prior_direct_debit {P : FamilyAnchorState D v O E}
    {H : P.LinkHistory} (ok : H.Original) (good : D.Sound)
    (covered : P.S.liveDirect.Sublist P.S.allLinks) (x : Fin v) :
    (oldNeighbors P.S.liveDirect x).length≤P.linkDebit x := by
  have m := (covered.filterMap (readAdjacent x)).length_le
  exact Nat.le_trans m (H.prior_degree_debit ok good x)

end BHPT.AtomPrep.FamilyAnchorState
