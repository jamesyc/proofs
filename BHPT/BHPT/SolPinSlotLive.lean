module
public import BHPT.SolPinSlotPaint
public import BHPT.AtomBulkFinishNative

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (a : Rat) (a0 : 0<a) (a1 : a≤C.leaf)
    (tag : Fin 5) (D₀ : Nat) (deg : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) A.hub)

local notation "P" => T.colors.bulkPaint t scale protect
local notation "sc(" i "," z ")" => T.slotPinPaintColumn a i z tag D₀ deg offer.unique a0 a1

theorem slot_pin_live (i : Fin g) (z : Fin v) (W : BulkSelection offer)
    {Z : List (Fin v)} {r : Nat} (same : offer.mask=A.actualPinPool Z r) :
    let st := BulkGauge.state P W.d W.k W.ω
    let G := rawTerminalGraph P st W.σ 1
    scoreOf ((sc(i,z)).late P W.d W.k W.ω) W.σ=
      (v:Rat)⁻¹*(W.namedStock same).nominalMean (fun h j x=>J.route.pinPart (T.sTask a G i z) h j x) := by
  intro st G
  rw [T.slot_pin_nominal a i z (W.namedStock same),BulkColumn.late,BulkColumn.score]
  let W₁ := W.namedStock same
  let pair := slotPinPairs A i
  let term := fun (q : A.HostHub×Fin v)=>
    (v:Rat)⁻¹*(T.slotPinAverage a i z q.1 q.2*adjacent G z q.2*
      indicator ((W₁.fibre q.1).bank.any (fun k=>decide ((W₁.copyName k).tip=q.2))))
  have row (j : Fin pair.length) :
      (sc(i,z)).coeff j*productValue (((sc(i,z)).wires j).map (BulkWire.late P W.d W.k W.ω)) W.σ=
        term (pair.get j) := by
    let h := (pair.get j).1
    let y := (pair.get j).2
    change (if y≠z then (v:Rat)⁻¹*T.slotPinAverage a i z h y else 0)*
      productValue ((if ne : y≠z then [BulkWinner.wire h.val y tag,.color (physicalPort (Edge.ofDistinct y z ne)) (1:Fin 5)]
        else []).map (BulkWire.late P W.d W.k W.ω)) W.σ=_
    by_cases ne : y≠z
    · rw [ite_eq_left ne,dite_eq_left ne]
      change (v:Rat)⁻¹*T.slotPinAverage a i z h y*
        (((BulkWire.late P W.d W.k W.ω (BulkWinner.wire h.val y tag)).eval W.σ)*
          (((BulkWire.late P W.d W.k W.ω (.color (physicalPort (Edge.ofDistinct y z ne)) 1)).eval W.σ)*1))=_
      rw [BulkWinner.observed,BulkWinner.at_tip P W.d W.k W.ω (rosterHome A.hub) offer.named,Rat.mul_one]
      have edge :
          (BulkWire.late P W.d W.k W.ω (.color (physicalPort (Edge.ofDistinct y z ne)) 1)).eval W.σ=
            adjacent G z y := by
        change indicator (decide ((P).color st W.σ (physicalPort (Edge.ofDistinct y z ne))=some 1))=_
        have k := raw_terminal_adj P st W.σ 1 ne
        by_cases b : G.Adj z y
        · have l : G.Adj y z := G.adj_symm b
          rw [decide_eq_true (k.mp l)]
          exact (ite_eq_left b).symm
        · have l : ¬G.Adj y z := fun e=>b (G.adj_symm e)
          rw [decide_eq_false (fun e=>l (k.mpr e))]
          exact (ite_eq_right b).symm
      rw [edge]
      change (v:Rat)⁻¹*T.slotPinAverage a i z h y*
        (indicator ((W₁.fibre h).bank.any (fun k=>decide ((W₁.copyName k).tip=y)))*adjacent G z y)=
        (v:Rat)⁻¹*(T.slotPinAverage a i z h y*adjacent G z y*
          indicator ((W₁.fibre h).bank.any (fun k=>decide ((W₁.copyName k).tip=y))))
      grind
    · have e : y=z := Classical.not_not.mp ne
      have h0 : adjacent G z y=0 := by
        rw [e]; exact ite_eq_right (G.adj_irrefl z)
      rw [ite_eq_right ne,Rat.zero_mul]
      change 0=(v:Rat)⁻¹*(T.slotPinAverage a i z h y*adjacent G z y*
        indicator ((W₁.fibre h).bank.any (fun k=>decide ((W₁.copyName k).tip=y))))
      rw [h0,Rat.mul_zero,Rat.zero_mul,Rat.mul_zero]
  let score (j : Fin pair.length) := (sc(i,z)).coeff j *
    productValue (((sc(i,z)).wires j).map (BulkWire.late P W.d W.k W.ω)) W.σ
  change ((List.finRange pair.length).map score).sum=_
  rw [show (List.finRange pair.length).map score=(List.finRange pair.length).map (fun j=>term (pair.get j)) from
    List.map_congr_left (fun j _=>row j),bulk_map_fin]
  change (((slotPinHubs A i).flatMap fun h=>(List.finRange v).map (h,·)).map term).sum=_
  rw [bulk_sum_flat,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [List.map_map,anchorSum,←rat_sum_map_scale]
  rfl

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
