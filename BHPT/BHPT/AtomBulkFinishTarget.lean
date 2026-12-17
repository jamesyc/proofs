module
public import BHPT.AtomBulkFinishSpeaker

@[expose] public section

/-! # The unexcluded signed one- or two-site coefficient at a live source

There are two cases, not a synthetic extra deterministic color.
The additional ordinary physical edge is used precisely if the
prescription contains the last free vertex as its pivot.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}


namespace BulkSnapshot.Screens
variable {S : AtomTemplate v g} {home : Fin g→Fin v→Prop} {b : Nat}
    {I : BulkInk c} {ρ : Rat} {L : BulkLocal S B I home b p ρ} {G : BulkGround home b}
    {z : Fin v} {H : BulkSnapshot B P I.ordinaryEdge s C a}
    {i : Fin g} {D : Trace v} {allowed : Fin v→Bool}
    {q : Rat} {d j k l : Nat}

theorem target (Y : H.Screens Q r z J K α δ st σ)
    (m : Level (P:=P) (C:=C) i D allowed st σ η)
    (T : BulkDemand L G st σ)
    (listed : (⟨L.source,L.trials⟩ : BulkWriter v p)∈J)
    (rank : S.free≤K) (fixed : 0<S.fixed)
    (rate : (v:Rat)*p≤α) (profile : L.source.first=P.base)
    (active : ∀ x y,y∉G.banned (.inl x)→P.queryEdge x y=true)
    (two : D.length≤2) (old : FixedQueryGood Q r i D)
    (more : T.position+1=S.free→FixedQueryGood Q r i (D++[T.pivot]))
    (guard : anchorReject allowed≤d)
    (slot : anchorReject (P.staticSlot i)≤j)
    (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (cap : ∀ x,(G.banned (.inl x)).length≤l)
    (mass : ∀ y,0≤anchorMeasure (((aux P).tags st σ).raw i D) allowed y ∧
      anchorMeasure (((aux P).tags st σ).raw i D) allowed y≤q) :
    Box (anchorObserve (((aux P).tags st σ).raw i D) allowed T.source-T.target)
      (frame v C (α^3) η δ d (j+3*k) l q) := by
  let f := unitPrice L.root L.trials T.shape
  let price := fun u => if T.position+1=S.free then
    f u*(aux P).probe I.ordinaryEdge st σ i T.pivot u else f u
  let obs := fun a => anchorObserve (((aux P).tags st σ).raw i D) allowed a
  have registered : f∈BulkWriter.profiles J K α :=
    BulkWriter.profile_mem J K α T.shape L.root L.trials listed rank fixed L.positive T.size T.few rate
  have beta0 := cube0 Y.one
  have raw : Box (obs price-T.target) (bill v C (α^3) η δ d (j+3*k)) := by
    rw [reference T profile]
    by_cases root : T.position+1=S.free
    · have close := Y.withEdge m two registered T.pivot (more root)
      have e := static_size (D:=D++[T.pivot]) (good_fixed_window (more root))
        (by simp only [List.length_append,List.length_singleton];omega) slot edge
      simp only [obs,price,ite_eq_left root,f]
      exact close.weaken (monotone guard e beta0 H.rate.C0 H.rate.v0)
    · have close := Y.without m two registered old
      have e := static_size (D:=D) (good_fixed_window old) (by omega) slot edge
      simp only [obs,price,ite_eq_right root,f]
      exact close.weaken (monotone guard e beta0 H.rate.C0 H.rate.v0)
  have bounded (y) : Box (price y) (α^3*C) := by
    unfold price
    split
    · exact (BulkWriter.profile_priced J K α Y.one registered y).mul (H.probe_cap i _ _)
    · exact Y.widen _ f registered
  let gate := G.seen (pins T.shape)
  have actual : T.source=anchorNum price gate := source_true T H active i
  have lost : Box (obs T.source-obs price) ((anchorReject gate:Rat)*(q*(α^3*C))) :=
    trim gate price T.source actual _ mass bounded
  have q0 := Rat.le_trans (mass z).1 (mass z).2
  have debit : Box (obs T.source-obs price) (((3*l:Nat):Rat)*(q*(α^3*C))) :=
    lost.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (G.cheap _ T.few cap))
      (Rat.mul_nonneg q0 (Rat.mul_nonneg beta0 H.rate.C0)))
  have both := raw.add debit
  rw [show obs price-T.target+(obs T.source-obs price)=obs T.source-T.target by grind] at both
  exact both

end BulkSnapshot.Screens
end BHPT.AtomPrep.PinMerge
