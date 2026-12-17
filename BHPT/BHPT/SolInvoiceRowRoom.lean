module
public import BHPT.TerminalMarkInvoice

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Survey
open Coins Nibble PinMerge PinColor Binary TerminalMoments Decomp
variable {g v K c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v}
    (P : BulkBoard R v c) (H : D.Routing A) (V : Survey D v)

theorem invoice_row_bound (i : Fin g) (axis : V.axis=.row i) (e : Rat)
    {w : Nat} {limit : Fin g→Nat} (w0 : 0<w) (cost : D.Costed w v limit)
    (thin : P.Sparse) (within : (F i).order≤v) :
    V.invoice P H e≤
      (v:Rat)*(singletonFixedFee P e+singletonSurcharge P*((v:Rat)/(w:Rat)))+
        singletonTicket P*((3*(P.radius*(3*v)):Nat):Rat) := by
  unfold invoice
  rw [axis]
  simp only [Stripe.sites,List.map_map,Function.comp_def]
  rw [List.map_congr_left (fun y _ => V.account_exact P H e i y)]
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange,rat_sum_map_scale]
  have ac := Rat.le_of_lt (Rat.inv_pos.mpr P.bank.positive)
  have amp := Rat.le_trans (by decide : (0:Rat)≤1) P.window.constant
  have tc : 0≤singletonTicket P := Rat.mul_nonneg ac (Rat.mul_nonneg ac amp)
  have sc : 0≤singletonSurcharge P := by
    unfold singletonSurcharge BulkDemand.publicCap
    have p := Rat.mul_nonneg (Rat.pow_nonneg (n:=3) amp) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos
      (n:=36) P.bank.positive)))
    have u := Rat.add_nonneg p P.window.raw
    exact Rat.add_nonneg (Rat.mul_nonneg u (Rat.le_of_lt (Rat.inv_pos.mpr P.window.min))) tc
  have miss₀ := P.loss_row thin cost i within
  have eq : ((List.finRange v).map fun y => (P.lost i y:Rat)).sum=
      (((List.finRange v).map fun y => P.lost i y).sum:Rat) := by
    rw [PinColor.cast_sum_nat,List.map_map]; rfl
  have miss : ((List.finRange v).map fun y => (P.lost i y:Rat)).sum≤((3*(P.radius*(3*v)):Nat):Rat) := by
    rw [eq]
    exact Rat.natCast_le_natCast.mpr miss₀
  have each : (R.exceptionCost P.label P.slots P.edges i:Rat)≤(v:Rat)/(w:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (R.budget P.label P.slots P.edges cost i)
    rw [Rat.natCast_mul] at h
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr w0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr w0)),Rat.mul_comm]
    exact h
  have he := Rat.mul_le_mul_of_nonneg_left each sc
  have x := rat_add_le (show singletonFixedFee P e≤singletonFixedFee P e from Rat.le_refl) he
  have ht := Rat.mul_le_mul_of_nonneg_left x (Rat.natCast_nonneg (a:=v))
  have hm := Rat.mul_le_mul_of_nonneg_left miss tc
  exact rat_add_le ht hm

theorem invoice_row_room (i : Fin g) (axis : V.axis=.row i) (e pay : Rat)
    {w : Nat} {limit : Fin g→Nat} (w0 : 0<w) (v0 : 0<v)
    (cost : D.Costed w v limit) (thin : P.Sparse) (within : (F i).order≤v)
    (room : 3*BulkReport.error P+P.floor⁻¹*e+singletonSurcharge P/(w:Rat)+
        9*singletonTicket P*(P.radius:Rat)/(v:Rat)≤pay) :
    V.invoice P H e≤pay*((v:Rat)*(v:Rat)) := by
  have h := V.invoice_row_bound P H i axis e w0 cost thin within
  have vR := Rat.natCast_pos.mpr v0
  have r := Rat.mul_le_mul_of_nonneg_right room (Rat.le_of_lt (Rat.mul_pos vR vR))
  have ee : (v:Rat)*(singletonFixedFee P e+singletonSurcharge P*((v:Rat)/(w:Rat)))+
      singletonTicket P*((3*(P.radius*(3*v)):Nat):Rat)=
    (3*BulkReport.error P+P.floor⁻¹*e+singletonSurcharge P/(w:Rat)+
        9*singletonTicket P*(P.radius:Rat)/(v:Rat))*((v:Rat)*(v:Rat)) := by
    have inv := Rat.inv_mul_cancel (v:Rat) (Rat.ne_of_gt vR)
    unfold singletonFixedFee
    simp only [Rat.div_def,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  exact Rat.le_trans (ee ▸ h) r

end BHPT.AtomPrep.AtomDecomposition.Survey
