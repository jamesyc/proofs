module
public import BHPT.AtomAnchorShortRun
public import BHPT.AtomAnchorSourceFar

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

private theorem count_not_and {α : Type} (L : List α) (P Q : α→Bool) :
    L.countP (fun y => !(P y && Q y))≤L.countP (fun y => !P y)+L.countP (fun y => !Q y) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases h : P a <;> cases z : Q a <;>
      simp only [List.countP_cons,h,z,Bool.false_and,Bool.true_and,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem anchor_reject_and (P Q : Fin v→Bool) :
    anchorReject (fun y => P y && Q y)≤anchorReject P+anchorReject Q := by
  unfold anchorReject
  simpa only [List.countP_eq_length_filter] using count_not_and (List.finRange v) P Q

theorem anchor_reject_all {α : Type} (L : List α) (P : α→Fin v→Bool) :
    anchorReject (fun y => L.all (fun a => P a y))≤(L.map (fun a => anchorReject (P a))).sum := by
  induction L with
  | nil => simp [anchorReject]
  | cons a L ih =>
    change anchorReject (fun y => P a y && L.all (fun b => P b y))≤anchorReject (P a)+_
    exact Nat.le_trans (anchor_reject_and _ _) (Nat.add_le_add_left ih _)

theorem NativeAnchorPaint.static_reject_bound (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (i : Fin g) (L : List (Fin v)) (s e : Nat)
    (slot : anchorReject (P.staticSlot i)≤s)
    (edge : ∀ x∈L,anchorReject (P.queryEdge x)≤e) :
    anchorReject (P.queryLegal W i L)≤anchorReject W+s+L.length*e := by
  have p := anchor_reject_and (fun y => W y && P.staticSlot i y) (fun y => L.all (fun x => P.queryEdge x y))
  have q := anchor_reject_and W (P.staticSlot i)
  have r := anchor_reject_all L P.queryEdge
  have t := DegreeLedger.sum_map_le L (fun x => anchorReject (P.queryEdge x)) (fun _ => e) edge
  rw [DegreeLedger.sum_map_const,Nat.mul_comm e L.length] at t
  unfold NativeAnchorPaint.queryLegal
  omega

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

theorem current_fixed_query (A : FamilyAnchorState D v O E) (good : D.Sound)
    (meeting : ∀ i,(D i).MeetingOlder) (guests : A.GuestFar) (hosts : A.FixedFar)
    (i : Fin g) (hk : (A.A i).1<(D i).newOrder.length) (r : Nat) (room : 2*r≤A.S.radius) :
    FixedQueryGood (hubIncidence (rosterHome A.S.fixedHubs)) r i ((A.A i).2.directLabels hk) := by
  let rows := (A.A i).2
  let L := rows.directLabels hk
  have split : rows.earlierLabels hk=L++((D i).bridge ((D i).current (A.A i).1 hk)).map rows.label := by
    simp [L,AnchorPrefix.directLabels,AnchorPrefix.earlierLabels,AnchorTopology.earlier]
  have sub := rows.direct_in_earlier hk
  refine ⟨(List.nodup_append.mp (split ▸ rows.earlier_labels_nodup (good i) hk)).1,?_⟩
  intro a ha b hb ne h
  have r' := radius_widen room h
  simp only [fixedQueryNames,List.mem_cons,List.mem_map] at ha hb
  rcases ha with rfl|⟨a,m,rfl⟩ <;> rcases hb with rfl|⟨b,n,rfl⟩
  · exact ne rfl
  · exact A.earlier_far_guest good guests i hk (sub n) r'
  · exact A.earlier_far_guest good guests i hk (sub m) (radius_reverse (hub_incidence_symm _) r')
  · exact A.earlier_far_pair good hosts i (meeting i) hk (sub m) (sub n) (fun p => ne (congrArg Sum.inl p)) r'

end BHPT.AtomPrep.FamilyAnchorState
