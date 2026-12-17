module
public import BHPT.AtomDecompVnames

@[expose] public section

/-! Transfer the conditional signed score to the actual physical
payment with an arbitrary legal draw, including a draw selected by
other simultaneous tests. -/
namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinSample PinSample.Meter
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

theorem original_position (i : Fin H.attach.length) :
    (B.hubIndex (H.attach.get i)).val=i.val := by
  have nd : H.Nodup :=
    List.Pairwise.of_map hubKey (fun _ _ ne e => ne (congrArg hubKey e)) B.unique
  let h := H.attach.get i
  let j := Classical.choose (List.mem_iff_get.mp h.property)
  have eq : H.get j=h.val := Classical.choose_spec (List.mem_iff_get.mp h.property)
  have a : i.val<H.length := by simpa only [List.length_attach] using i.isLt
  have use : H[j.val]=H[i.val] := by
    change H.get j=H[i.val]
    rw [eq]
    change (H.attach[i.val]).val=_
    rw [List.getElem_attach]
  exact nd.getElem_inj.mp use

theorem factual_paid (P : PinArray H) {L : List (List B.Copy)} (paid : Joint B.stock L) :
    B.factual P L=P.debit (B.allocation paid) := by
  have len : L.length=H.attach.length := by rw [paid.length,B.stock_length,List.length_attach]
  apply Block.sample_map (fun h => Block.indexed (B.fibre h) (B.signedCard P h))
    (fun h => ((List.finRange h.val.pins).map fun j =>
        P.read h j ((B.allocation paid).assigned h j).tip).sum) H.attach L len
  intro i
  let h := H.attach.get i
  change Card.eval ((List.finRange h.val.pins).map (B.signedCard P h))
    (L.get (Fin.cast len.symm i))=_
  rw [Card.eval_position]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have yes : i.val<L.length := len.symm ▸ i.isLt
  have eq := B.realized_one_fibre paid h j (fun p => P.read h j p.tip)
  have t : (B.hubIndex h).val=i.val := B.original_position i
  rw [t,List.getElem?_eq_getElem yes] at eq
  rw [signedCard,Card.value_priced]
  exact eq

noncomputable def signedAlarm (P : PinArray H) (q : TailScale) (L : List (List B.Copy)) : Bool :=
  decide (q.error≤B.factual P L-B.conditioned P ∨ q.error≤B.conditioned P-B.factual P L)

theorem signed_bound (P : PinArray H) (q : TailScale) (safe : P.Safe q) :
    jointMean B.stock (fun L => indicator (B.signedAlarm P q L))≤q.loss+q.loss := by
  have t := Block.two_sided (B.signedRows P) q (B.small_signed safe)
    (by rw [B.reserve_signed]; exact safe.burn)
  rw [B.source_signed,B.predicted_signed] at t
  exact t

theorem paid_control {P : PinArray H} {q : TailScale} {L : List (List B.Copy)}
    (paid : Joint B.stock L) (ok : B.signedAlarm P q L=false) :
    -q.error<P.debit (B.allocation paid)-B.conditioned P ∧
      P.debit (B.allocation paid)-B.conditioned P<q.error := by
  unfold signedAlarm at ok
  rw [B.factual_paid _ paid] at ok
  have h := of_decide_eq_false ok
  have l := Rat.not_le.mp (fun a => h (.inr a))
  have r := Rat.not_le.mp (fun a => h (.inl a))
  exact ⟨by grind,r⟩

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
