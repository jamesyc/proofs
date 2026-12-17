module
public import BHPT.PathCaseAOrigBank
public import BHPT.PathCaseAPaintP3

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary Decomp AtomDecomposition FamilyAnchorState NativeAnchorRun
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (B : BulkBoard R v c) (M : B.Changes)
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    {limit L : Fin g→Nat} {exp : Nat} {price C err : Rat}

theorem path_degree_enrolled_native (pre : BulkSeed.Tests R v)
    (mark : Fin D.jobs.length→Nat→Bool) (same : ∀ a x,B.tagged M a x=mark a x.val)
    (y : Fin v) :
    B.plainPathDegree M∈BulkSeed.withPathDegree pre mark y := by
  have e : B.plainPathDegree M=(fun a (x : BulkSeed.Site (R:=R) y a)=>
    if mark a x.val then 0 else (localDegree (BulkSeed.emptyRow (R:=R) y a) x:Rat)) := by
    funext a x
    unfold plainPathDegree
    rw [same]
    rfl
  rw [e]
  exact List.mem_cons_self

theorem path_degree_banked_from_original (dom : D.Recrop U) (early : B.Earlier)
    (Mrun : NativeAnchorRun good p A W) (zero : ∀ i,(A.cur.A i).1=0) (names : B.label=Z.cur.label)
    (ready : U.Ready L w v exp price C) (cost : D.Costed w v limit)
    (A₀ : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation A₀.hub (A₀.actualPinPool Y r))
    (keep : A₀.extendsOld J B.label) (bound : B.floor⁻¹*B.amp≤C)
    (V : BulkSeed.Tests R v) (mark : Fin D.jobs.length→Nat→Bool)
    (same : ∀ a x,B.tagged M a x=mark a x.val)
    (review : ∀ i y,∀ q∈BulkSeed.withPathDegree V mark y,
      BulkSeed.NewScore ((B.seed.atSlot i y q).onOriginal U) Mrun Z tr U err C)
    (i : Fin g) (y : Fin v)
    (s t n : Rat)
    (sk : let T := B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)
       Box (A₀.skelScore (T.scaledRow v)) s)
    (pin : let T := B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)
       Box (A₀.paidScore J (T.scaledRow v)) t)
    (drift : let T := B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)
       Box ((T.pulse.onOriginal U).compensator Mrun tr/(v:Rat)) n)
    (fee0 : 0≤s+t+(err+n)) :
    (B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)).Banked (s+t+(err+n)) := by
  let T := B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)
  have b : T.peak≤C := by
    change B.floor⁻¹*B.amp^1≤C
    rwa [Rat.pow_one]
  have run := review i y (B.plainPathDegree M) (B.path_degree_enrolled_native M V mark same y)
  rw [←B.slot_static i y (B.plainPathDegree M) (B.plain_path_coeffs M)] at run
  exact T.bank_on_original dom early (zero i) names Mrun ready cost A₀ J b keep sk pin run drift fee0

end BHPT.AtomPrep.PinMerge.BulkBoard
