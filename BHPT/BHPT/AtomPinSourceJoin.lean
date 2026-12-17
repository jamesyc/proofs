module
public import BHPT.AtomPinSetChoose
public import BHPT.AtomDecompStarget

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies

open Coins Nibble
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

private theorem fibre_sum_agrees {α β : Type} (J : List β) (L : List (List α))
    (len : L.length=J.length) (f : β→List α→Nat) (g : β→Nat)
    (same : ∀ j : Fin J.length,f (J.get j) (L.get (Fin.cast len.symm j))=g (J.get j)) :
    PinSample.fibreSum (J.map f) L=(J.map g).sum := by
  induction J generalizing L with
  | nil => cases L <;> rfl
  | cons j J ih =>
    cases L with
    | nil => simp at len
    | cons a L =>
      have e : L.length=J.length := Nat.succ.inj len
      have first : f j a=g j := same ⟨0,by simp⟩
      have rest (j' : Fin J.length) :
          f (J.get j') (L.get (Fin.cast e.symm j'))=g (J.get j') :=
        same ⟨j'.val+1,Nat.succ_lt_succ j'.isLt⟩
      simp only [List.map_cons,PinSample.fibreSum,List.sum_cons,first,ih L e rest]

theorem hub_rank (j : Nat) (hj : j<H.attach.length) :
    (B.hubIndex H.attach[j]).val=j := by
  let h := H.attach[j]
  let i := Classical.choose (List.mem_iff_get.mp h.property)
  have orig : H.get i=h.val := Classical.choose_spec (List.mem_iff_get.mp h.property)
  have q : h.val=H[j]'(by simpa only [List.length_attach] using hj) := by
    simp only [h,List.getElem_attach]
  have e : hubKey (H.get i)=hubKey (H[j]'(by simpa only [List.length_attach] using hj)) := congrArg hubKey (orig.trans q)
  have s : (H.map hubKey)[i.val]'(by simpa only [List.length_map] using i.isLt)=
      (H.map hubKey)[j]'(by simpa only [List.length_map,List.length_attach] using hj) := by
    simpa only [List.getElem_map,List.get_eq_getElem] using e
  exact B.unique.getElem_inj.mp s

theorem weighted_value_realized {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h //h∈H}) (w : Fin h.val.pins→Nat) (f : PinName v g→Nat) :
    B.weightedValue h w f (L.get (Fin.cast paid.length.symm (B.hubIndex h)))=
      Series (fun j => w j*f ((B.allocation paid).assigned h j)) := by
  unfold weightedValue
  congr 1
  funext j
  congr 1
  let row := L.get (Fin.cast paid.length.symm (B.hubIndex h))
  have fit : j.val<row.length := (B.row_legal paid h).1.symm ▸ j.isLt
  change (row[j.val]?).elim 0 (fun k => f (B.copyName k))=_
  rw [List.getElem?_eq_getElem fit]
  rfl

theorem fixed_credit_realized {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h //h∈H}) (w : Fin h.val.pins→Nat) (x : Fin v) :
    B.fixedCredit h w x (L.get (Fin.cast paid.length.symm (B.hubIndex h)))=
      Series (fun j => if ((B.allocation paid).assigned h j).tip=x then w j else 0) := by
  unfold fixedCredit
  congr 1
  funext j
  let row := L.get (Fin.cast paid.length.symm (B.hubIndex h))
  have fit : j.val<row.length := (B.row_legal paid h).1.symm ▸ j.isLt
  change (if (row[j.val]?).map (fun k => (B.copyName k).tip)=some x then w j else 0)=_
  rw [List.getElem?_eq_getElem fit]
  simp only [Option.map_some,Option.some.injEq]
  rfl

theorem real_set_score {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (w : SourceWeights H) (Y : List (Fin v)) :
    PinSample.fibreSum ((B.setScores w Y).map Prod.snd) L=
      (H.attach.map (fun h => Series (fun j =>
        w h j*fixedSetValue Y ((B.allocation paid).assigned h j)))).sum := by
  have len : L.length=H.attach.length :=
    paid.length.trans (B.stock_length.trans (List.length_attach).symm)
  unfold setScores
  rw [List.map_map]
  apply fibre_sum_agrees H.attach L len
  intro j
  have k : (B.hubIndex (H.attach.get j)).val=j.val := B.hub_rank j.val j.isLt
  have eq : Fin.cast paid.length.symm (B.hubIndex (H.attach.get j))=Fin.cast len.symm j := Fin.ext k
  rw [←eq]
  exact B.weighted_value_realized paid (H.attach.get j) (w (H.attach.get j)) (fixedSetValue Y)

theorem real_fixed_score {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (w : SourceWeights H) (x : Fin v) :
    PinSample.fibreSum ((B.fixedScores w x).map Prod.snd) L=
      (H.attach.map (fun h => Series (fun j =>
        if ((B.allocation paid).assigned h j).tip=x then w h j else 0))).sum := by
  have len : L.length=H.attach.length :=
    paid.length.trans (B.stock_length.trans (List.length_attach).symm)
  unfold fixedScores
  rw [List.map_map]
  apply fibre_sum_agrees H.attach L len
  intro j
  have k : (B.hubIndex (H.attach.get j)).val=j.val := B.hub_rank j.val j.isLt
  have eq : Fin.cast paid.length.symm (B.hubIndex (H.attach.get j))=Fin.cast len.symm j := Fin.ext k
  rw [←eq]
  exact B.fixed_credit_realized paid (H.attach.get j) (w (H.attach.get j)) x

end BHPT.AtomPrep.PinMerge.FrozenHubCopies

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable (A : D.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (B : FrozenHubCopies A.hub (A.actualPinPool Z r))

include A in
theorem linked_charge_zero : D.offHubs (FamilyAnchorState.anchorCharge D) := by
  intro i a m
  have d := (A.valid i).link_zero (Or.inr m)
  have s := (A.valid i).hubsInside m
  have old : a∈(D i).old := List.mem_append_left _ s
  have no : a∉(D i).newOrder := fun h =>
    (List.nodup_append.mp (A.valid i).anchorsDistinct).2.2 _ old _ h rfl
  simp [FamilyAnchorState.anchorCharge,d,no]

theorem old_credit_of_joint {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (radius pair cap : Nat) (x : Fin v) :
    labelMultiplicity (A.initialCharges (B.allocation paid)) x =
      (D.nonhubSites.map (fun a => if A.label a.1 a.2=x then
        sitePrice (FamilyAnchorState.anchorCharge D) a else 0)).sum+
      PinSample.fibreSum
        ((B.fixedScores (A.pinRow (FamilyAnchorState.anchorCharge D)) x).map Prod.snd) L := by
  let W := FamilyAnchorState.anchorCharge D
  have bill := A.initial_charge_exact (B.allocation paid) radius pair cap x
  change labelMultiplicity (A.initialCharges (B.allocation paid)) x=
    Series (fun i => (((D i).placedIDs 0).map (fun a =>
      if x=A.oldLabel (B.allocation paid) i a then W i a else 0)).sum) at bill
  simp only [AnchorTopology.placedIDs,List.take_zero,List.append_nil] at bill
  rw [bill,B.real_fixed_score]
  exact A.old_target (B.allocation paid) A.linked_charge_zero x

theorem charged_start_of_sources {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (radius pair cap slack skel pin : Nat) (room : skel+pin≤cap+slack)
    (s : ∀ x,(D.nonhubSites.map (fun a => if A.label a.1 a.2=x then
      sitePrice (FamilyAnchorState.anchorCharge D) a else 0)).sum≤skel)
    (p : ∀ x,PinSample.fibreSum
        ((B.fixedScores (A.pinRow (FamilyAnchorState.anchorCharge D)) x).map Prod.snd) L≤pin) :
    (A.chargedAnchors (B.allocation paid) radius pair cap).Priced slack := by
  apply A.charged_start
  intro x
  rw [A.old_credit_of_joint B paid radius pair cap x]
  exact Nat.le_trans (Nat.add_le_add (s x) (p x)) room

end BHPT.AtomPrep.AtomDecomposition.Scaffold
