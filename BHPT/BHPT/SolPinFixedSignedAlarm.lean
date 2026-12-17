module
public import BHPT.SolPinOneHitAlarm
public import BHPT.SolSignedPinAtHost
public import BHPT.AtomBulkFinishRoster

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)
    (w : (h : {h // h∈H})→Fin h.val.pins→Rat)
    (small : ∀ h j,Box (w h j) 1) (y : Fin v)

private theorem rows_sum {β : Type} (P : β→OneHitRow B.Copy) (f : β→Rat)
    (J : List β) (L : List (List B.Copy)) (len : L.length=J.length)
    (point : ∀ i : Fin J.length,(P (J.get i)).value (L.get (Fin.cast len.symm i))=f (J.get i)) :
    OneHitRow.actual (J.map P) L=(J.map f).sum := by
  induction J generalizing L with
  | nil => cases L <;> rfl
  | cons k J ih =>
    cases L with
    | nil => simp at len
    | cons q L =>
      have head : (P k).value q=f k := point ⟨0,Nat.succ_pos _⟩
      rw [List.map_cons,List.map_cons,List.sum_cons,OneHitRow.actual,head]
      have tail : L.length=J.length := Nat.succ.inj len
      rw [ih L tail]
      intro i
      exact point ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩

noncomputable def fixedSignedRow (h : {h // h∈H}) : OneHitRow B.Copy := open Classical in
  if hit : ∃ k∈(B.fibre h).bank,(B.copyName k).tip=y then
    .atCopy (B.fibre h) (Classical.choose hit) (w h) (small h) (Classical.choose_spec hit).1
  else .zero (B.fibre h)

noncomputable def fixedSignedRows := H.attach.map (B.fixedSignedRow w small y)

theorem fixed_signed_source :
    OneHitRow.source (B.fixedSignedRows w small y)=B.stock := by
  unfold fixedSignedRows OneHitRow.source stock
  rw [List.map_map]
  apply List.map_congr_left
  intro h _
  simp only [Function.comp_def]
  unfold fixedSignedRow
  split <;> rfl

theorem fixed_signed_actual {L : List (List B.Copy)} (paid : Joint B.stock L) :
    OneHitRow.actual (B.fixedSignedRows w small y) L=
      B.signedSourceRead (fun h j z=>if z=y then w h j else 0) L := by
  rw [B.signed_read_actual _ paid]
  unfold fixedSignedRows
  apply B.rows_sum _ _ H.attach L (paid.length.trans (B.stock_length.trans (List.length_attach).symm))
  intro i
  let h := H.attach.get i
  let l := L.get (Fin.cast paid.length.symm (B.hubIndex h))
  have len : L.length=H.attach.length :=
    paid.length.trans (B.stock_length.trans (List.length_attach).symm)
  have castRead : Fin.cast len.symm i=Fin.cast paid.length.symm (B.hubIndex h) :=
    Fin.ext (B.hub_rank i.val i.isLt).symm
  change (B.fixedSignedRow w small y h).value (L.get (Fin.cast len.symm i))=_
  rw [castRead]
  change (B.fixedSignedRow w small y h).value l=_
  unfold fixedSignedRow
  split
  next hit =>
    let k := Classical.choose hit
    have kt := Classical.choose_spec hit
    change ((List.finRange h.val.pins).map (fun j=>if l[j.val]?=some k then w h j else 0)).sum=_
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    have fits : j.val<l.length := (B.row_legal paid h).1.symm ▸ j.isLt
    rw [List.getElem?_eq_getElem fits]
    have e : (B.copyName l[j.val]).tip=y ↔ l[j.val]=k := by
      constructor
      · intro q
        exact B.fibre_tip_unique h ((B.row_legal paid h).2.2 (List.getElem_mem fits))
          kt.1 (q.trans kt.2.symm)
      · intro eq
        exact eq.symm ▸ kt.2
    change (if some l[j.val]=some k then w h j else 0)=
      if (B.copyName l[j.val]).tip=y then w h j else 0
    simp only [Option.some.injEq,e]
  next miss =>
    change 0=((List.finRange h.val.pins).map (fun j=>if ((B.allocation paid).assigned h j).tip=y then w h j else 0)).sum
    have no (j : Fin h.val.pins) : ((B.allocation paid).assigned h j).tip≠y :=
      fun e=>miss ⟨B.choice paid h j,B.choice_mem paid h j,e⟩
    simp only [no,ite_false,rat_sum_const,Rat.mul_zero]

noncomputable def fixedSignedAlarm (q : TailScale)
    (step : q.scale*4≤1/2)
    (burn : 32*q.scale*q.scale*(H.length:Rat)≤1/2) : Alarm B.stock :=
  let P := B.fixedSignedRows w small y
  have l : P.length=H.length := by simp only [P,fixedSignedRows,List.length_map,List.length_attach]
  (B.fixed_signed_source w small y) ▸ OneHitRow.alarm P q step (by rw [l]; exact burn)

theorem fixed_signed_pass (q : TailScale) (step : q.scale*4≤1/2)
    (burn : 32*q.scale*q.scale*(H.length:Rat)≤1/2)
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (ok : (B.fixedSignedAlarm w small y q step burn).signal L=false) :
    Box (B.signedSourceRead (fun h j z=>if z=y then w h j else 0) L-
      B.signedSourceMean (fun h j z=>if z=y then w h j else 0)) q.error := by
  let P := B.fixedSignedRows w small y
  have l : P.length=H.length := by simp only [P,fixedSignedRows,List.length_map,List.length_attach]
  have b : 32*q.scale*q.scale*(P.length:Rat)≤1/2 := by rwa [l]
  have proofEq : ∀ {F G : List (Fibre B.Copy)} (eq : F=G) (a : Alarm F),
      (eq ▸ a : Alarm G).signal=a.signal := by
    intro _ _ eq a
    cases eq
    rfl
  have read : (OneHitRow.alarm P q step b).signal L=false := by
    unfold fixedSignedAlarm at ok
    rwa [proofEq] at ok
  have h := OneHitRow.invoice P q step b L read
  rw [B.fixed_signed_actual w small y paid,B.fixed_signed_source w small y,
    joint_agree (fun L' pin=>B.fixed_signed_actual w small y pin),B.signed_read_mean] at h
  exact h

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
