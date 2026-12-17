module
public import BHPT.TerminalMarkInstall

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Survey
open Coins Nibble PinMerge PinColor Binary TerminalMoments Decomp
variable {g v K c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v}
    (P : BulkBoard R v c) (H : D.Routing A) (V : Survey D v)

/-- The real matching invoice uses the actual exception and later-anchor
exclusion counts, but its prices do not depend on the signed coefficient.
All singleton terminal, physical-incidence and plain reports have these
same prices. -/
noncomputable def singletonTicket : Rat := P.floor⁻¹*(P.floor⁻¹*P.amp)

noncomputable def singletonSurcharge : Rat :=
  BulkDemand.publicCap K P.amp P.floor P.δ P.error P.μ+singletonTicket P

noncomputable def singletonFixedFee (e : Rat) : Rat :=
  BulkReport.error P*((3*v:Nat):Rat)+P.floor⁻¹*((v:Rat)*e)

private theorem ticket_eq (i : Fin g) (y : Fin v) : (V.notice P H (i,y)).ticket=singletonTicket P := by
  unfold notice BulkReport.ticket BulkReport.peak singletonTicket
  change P.floor⁻¹*(P.floor⁻¹*P.amp^[y].length)=_
  rw [List.length_singleton,Rat.pow_one]

private theorem surcharge_eq (i : Fin g) (y : Fin v) :
    (V.notice P H (i,y)).surcharge=singletonSurcharge P := by
  unfold BulkReport.surcharge singletonSurcharge
  rw [V.ticket_eq P H]

theorem account_exact (e : Rat) (i : Fin g) (y : Fin v) :
    V.account P H e (i,y)=singletonFixedFee P e+
      singletonSurcharge P*(R.exceptionCost P.label P.slots P.edges i:Rat)+
      singletonTicket P*(P.lost i y:Rat) := by
  unfold account BulkBoard.debit BulkReport.costFor BulkReport.fee singletonFixedFee
  rw [V.ticket_eq P H,V.surcharge_eq P H]
  change _+_+P.floor⁻¹*((v:Rat)*e)+_=_ 
  grind

theorem invoice_column_bound (y : Fin v) (axis : V.axis=.column y) (e : Rat)
    {w : Nat} {limit : Fin g→Nat} (w0 : 0<w) (cost : D.Costed w v limit)
    (thin : P.Sparse) (dom : D.Recrop U) {cap : Nat}
    (capture : U.SmallCapture P.radius cap P.label) :
    V.invoice P H e≤
      (g:Rat)*(singletonFixedFee P e+singletonSurcharge P*((v:Rat)/(w:Rat)))+
        singletonTicket P*((2*cap:Nat):Rat) := by
  unfold invoice
  rw [axis]
  simp only [Stripe.sites,List.map_map,Function.comp_def]
  rw [List.map_congr_left (fun i _ => V.account_exact P H e i y)]
  rw [rat_sum_map_add,rat_sum_map_add,rat_sum_const,List.length_finRange,rat_sum_map_scale,rat_sum_map_scale]
  have ac := Rat.le_of_lt (Rat.inv_pos.mpr P.bank.positive)
  have tc' : 0≤singletonTicket P :=
    Rat.mul_nonneg ac (Rat.mul_nonneg ac (Rat.le_trans (by decide) P.window.constant))
  by_cases gz : g=0
  · subst g
    simp only [List.finRange_zero,List.map_nil,List.sum_nil]
    change (0:Rat)*singletonFixedFee P e+singletonSurcharge P*0+singletonTicket P*0≤
      0*(singletonFixedFee P e+singletonSurcharge P*((v:Rat)/(w:Rat)))+singletonTicket P*((2*cap:Nat):Rat)
    simp only [Rat.mul_zero,Rat.zero_mul,Rat.zero_add]
    exact Rat.mul_nonneg tc' Rat.natCast_nonneg
  · have gp : 0<g := by omega
    have tc : 0≤singletonTicket P := by rw [←V.ticket_eq P H ⟨0,gp⟩ y]; exact BulkReport.ticket0 _
    have sc : 0≤singletonSurcharge P := by rw [←V.surcharge_eq P H ⟨0,gp⟩ y]; exact BulkReport.surcharge0 _
    have miss0 := P.loss_column thin cost dom capture y
    have miss : ((List.finRange g).map fun i => (P.lost i y:Rat)).sum≤((2*cap:Nat):Rat) := by
      have q : ((List.finRange g).map fun i => (P.lost i y:Rat)).sum=
          (((List.finRange g).map fun i => P.lost i y).sum:Rat) := by
        rw [PinColor.cast_sum_nat,List.map_map]
        rfl
      rw [q]
      exact Rat.natCast_le_natCast.mpr miss0
    have each (i : Fin g) : (R.exceptionCost P.label P.slots P.edges i:Rat)≤(v:Rat)/(w:Rat) := by
      have h := Rat.natCast_le_natCast.mpr (R.budget P.label P.slots P.edges cost i)
      rw [Rat.natCast_mul] at h
      apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr w0)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr w0)),Rat.mul_comm]
      exact h
    have ex := rat_sum_map_le (List.finRange g) _ (fun _ => (v:Rat)/(w:Rat)) (fun i _ => each i)
    rw [rat_sum_const,List.length_finRange] at ex
    have hm := Rat.mul_le_mul_of_nonneg_left miss tc
    have he := Rat.mul_le_mul_of_nonneg_left ex sc
    grind

/-- State the exact size-normalized invoice budget required by the
paid initialized marked theorem. Even though the signed rows differ,
the quote uses one uniform bank fee and the original native ledger. -/
theorem invoice_column_room (y : Fin v) (axis : V.axis=.column y) (e pay : Rat) (e0 : 0≤e)
    {w : Nat} {limit : Fin g→Nat} (w0 : 0<w) (v0 : 0<v) (hosts : g≤2*v)
    (cost : D.Costed w v limit) (thin : P.Sparse) (dom : D.Recrop U) {cap : Nat}
    (capture : U.SmallCapture P.radius cap P.label)
    (room : 6*BulkReport.error P+2*P.floor⁻¹*e+2*singletonSurcharge P/(w:Rat)+
        singletonTicket P*((2*cap:Nat):Rat)/((v:Rat)*(v:Rat))≤pay) :
    V.invoice P H e≤pay*(v:Rat)*(v:Rat) := by
  have h := V.invoice_column_bound P H y axis e w0 cost thin dom capture
  have s0 : 0≤singletonSurcharge P := by
    unfold singletonSurcharge BulkDemand.publicCap singletonTicket
    have a0 := Rat.le_of_lt (Rat.inv_pos.mpr P.bank.positive)
    have amp0 := Rat.le_trans (by decide : (0:Rat)≤1) P.window.constant
    have n0 : 0≤P.amp^3 := Rat.pow_nonneg amp0
    have i0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) P.bank.positive))
    have u := Rat.add_nonneg (Rat.mul_nonneg n0 i0) P.window.raw
    simp only [Rat.div_def]
    have μ0 := Rat.le_of_lt (Rat.inv_pos.mpr P.window.min)
    exact Rat.add_nonneg (Rat.mul_nonneg u μ0) (Rat.mul_nonneg a0 (Rat.mul_nonneg a0 amp0))
  have floor0 := Rat.le_of_lt (Rat.inv_pos.mpr P.bank.positive)
  have vR := Rat.natCast_pos.mpr v0
  have wR := Rat.natCast_pos.mpr w0
  have er0 : 0≤BulkReport.error P := P.window.err0
  have fc0 : 0≤singletonFixedFee P e := Rat.add_nonneg
    (Rat.mul_nonneg er0 Rat.natCast_nonneg) (Rat.mul_nonneg floor0 (Rat.mul_nonneg Rat.natCast_nonneg e0))
  have x0 : 0≤singletonFixedFee P e+singletonSurcharge P*((v:Rat)/(w:Rat)) :=
    Rat.add_nonneg fc0 (Rat.mul_nonneg s0 (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr wR))))
  have gs := Rat.natCast_le_natCast.mpr hosts
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at gs
  have bound := Rat.mul_le_mul_of_nonneg_right gs x0
  have r := Rat.mul_le_mul_of_nonneg_right room (Rat.le_of_lt (Rat.mul_pos vR vR))
  have eq : (2*(v:Rat))*(singletonFixedFee P e+singletonSurcharge P*((v:Rat)/(w:Rat)))+
      singletonTicket P*((2*cap:Nat):Rat)=
    (6*BulkReport.error P+2*P.floor⁻¹*e+2*singletonSurcharge P/(w:Rat)+
      singletonTicket P*((2*cap:Nat):Rat)/((v:Rat)*(v:Rat)))*((v:Rat)*(v:Rat)) := by
    have muladd : ∀ x y z : Rat,(x+y)*z=x*z+y*z := by intros;grind
    rw [muladd,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos vR vR))]
    unfold singletonFixedFee
    simp only [Rat.div_def,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  have done := Rat.le_trans h (Rat.add_le_add_right.mpr bound)
  rw [eq] at done
  exact Rat.le_trans done (by simpa only [←Rat.mul_assoc] using r)

end BHPT.AtomPrep.AtomDecomposition.Survey
