module
public import BHPT.SmallCoreTerminalDamageRate
public import BHPT.StockConcentration

@[expose] public section

/-! Before choosing the correction, bound the actual cyclic residual
ledger and the actual rounded, damaged invoice on one common scale. -/
namespace BHPT.SmallCore.SafePairs.Native
open ComplementaryFlow BipartiteCopies

variable {l : Nat} (H : Graph l) {q : Fin H.edges.length→Rat}
  {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1} (C : (nativeShares H q lo hi).Choice)

theorem row_incident_permutation (i : Fin l) :
    (((nativeShares H q lo hi).row i).map (incidentEdge H)).Perm
      (H.edges.filter fun e => decide (i=e.low ∨ i=e.high)) := by
  let U := (nativeShares H q lo hi).row i
  have nd : (U.map (incidentEdge H)).Nodup := by
    apply List.pairwise_map.mpr
    apply ((List.nodup_finRange _).filter _).imp_of_mem
    intro a b ha hb ne eq
    have ea := ((mem_bucket ..).mp ha).2
    have eb := ((mem_bucket ..).mp hb).2
    exact ne (native_incident_inj H (ea.trans eb.symm) eq)
  apply (List.perm_ext_iff_of_nodup nd (H.nodup.filter _)).mpr
  intro e
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · intro yes
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp yes
    have me : (graphPairs H).incidence.right a=i := ((mem_bucket ..).mp am).2
    have ends := incidence_endpoints H a
    dsimp only at ends
    rw [me] at ends
    exact ⟨List.get_mem _ _,ends.elim (fun z => .inl z.1) (fun z => .inr z.1)⟩
  · rintro ⟨em,z|z⟩ <;> obtain ⟨j,hj⟩ := List.mem_iff_get.mp em
    · refine List.mem_map.mpr ⟨Pairs.lowerInc j,(mem_bucket ..).mpr ⟨List.mem_finRange _,?_⟩,?_⟩
      · simpa only [nativeShares,graphPairs,Pairs.incidence,Pairs.lowerInc,Fin.addCases_left,hj] using z.symm
      · simpa only [incidentEdge,Pairs.incidence,Pairs.lowerInc,Fin.addCases_left,id_eq] using hj
    · refine List.mem_map.mpr ⟨Pairs.upperInc j,(mem_bucket ..).mpr ⟨List.mem_finRange _,?_⟩,?_⟩
      · simpa only [nativeShares,graphPairs,Pairs.incidence,Pairs.upperInc,Fin.addCases_right,hj] using z.symm
      · simpa only [incidentEdge,Pairs.incidence,Pairs.upperInc,Fin.addCases_right,id_eq] using hj

private theorem rowMass_nat (E : List α) (f : α→Nat) :
    (mass E f:Rat)=rowMass E (fun e => (f e:Rat)) := by
  unfold mass rowMass
  rw [AtomPrep.PinColor.cast_sum_nat,List.map_map]
  rfl

private theorem rounded_inc_eq (b : Nat) (a : Fin (H.edges.length+H.edges.length)) :
    C.incRounded b a=invoice H C b (incidentEdge H a) ((graphPairs H).incidence.right a) := by
  refine Fin.addCases ?_ ?_ a <;> intro e
  · simp only [Shares.Choice.incRounded,incidentEdge,graphPairs,Pairs.incidence,Fin.addCases_left,id_eq]
    rw [invoice_low H C b _ (List.get_mem _ _),index_exact]
  · simp only [Shares.Choice.incRounded,incidentEdge,graphPairs,Pairs.incidence,Fin.addCases_right,id_eq]
    rw [invoice_high H C b _ (List.get_mem _ _),index_exact]

theorem rounded_bill_mass (b : Nat) (i : Fin l) :
    (mass H.edges (fun e => invoice H C b e i):Rat)=
      (mass ((nativeShares H q lo hi).row i) (C.incRounded b):Rat) := by
  rw [rowMass_nat,rowMass_nat]
  have P := row_incident_permutation H (q:=q) (lo:=lo) (hi:=hi) i
  have perm := Nibble.rat_sum_perm P (fun e => (invoice H C b e i:Rat))
  change rowMass (((nativeShares H q lo hi).row i).map (incidentEdge H))
    (fun e => (invoice H C b e i:Rat))=rowMass (H.edges.filter fun e => decide (i=e.low ∨ i=e.high))
      (fun e => (invoice H C b e i:Rat)) at perm
  have zeroOutside (L : List (Edge l)) :
      rowMass L (fun e => (invoice H C b e i:Rat))=
      rowMass (L.filter fun e => decide (i=e.low ∨ i=e.high)) (fun e => (invoice H C b e i:Rat)) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      by_cases m : i=e.low ∨ i=e.high
      · simp only [List.filter_cons,m,decide_true,ite_true]
        exact congrArg (fun v => (invoice H C b e i:Rat)+v) ih
      · simp only [List.filter_cons,m,decide_false]
        change (invoice H C b e i:Rat)+_ = _
        rw [invoice_off H C b e i m]
        exact (Rat.zero_add _).trans ih
  rw [zeroOutside,←perm]
  unfold rowMass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a am
  have hi : (graphPairs H).incidence.right a=i := ((mem_bucket ..).mp am).2
  have r := rounded_inc_eq H C b a
  rw [hi] at r
  exact congrArg (fun t : Nat => (t:Rat)) r.symm

theorem debit_mass_equals (missing : Edge l→Nat) (i : Fin l) :
    mass H.edges (fun e => debitInvoice H C missing e i)=
      mass (outgoingPairs H C i) missing := by
  let f := fun e => debitInvoice H C missing e i
  have point (e : Edge l) (em : e∈H.edges) :
      f e=if source H C e=i then missing e else 0 := by
    unfold f debitInvoice source
    rw [dite_eq_left em,dite_eq_left em]
    split <;> simp [eq_comm]
  have eq : mass H.edges f=mass H.edges (fun e => if source H C e=i then missing e else 0) := by
    unfold mass
    exact congrArg List.sum (List.map_congr_left point)
  rw [eq]
  unfold outgoingPairs bucket
  generalize H.edges=L
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases m : source H C e=i
    · simp only [mass,List.filter_cons,m,decide_true,ite_true,List.map_cons,List.sum_cons] at ih ⊢
      exact congrArg (fun v => missing e+v) ih
    · simp [mass,m] at ih ⊢
      exact ih

theorem rounded_bill_invoice (b : Nat) (missing : Edge l→Nat) (i : Fin l)
    (price : ∀ e∈H.edges,∀ x,debitInvoice H C missing e x≤b*invoice H C b e x) :
    rowBill H b (invoice H C b) (debitInvoice H C missing) i+
      mass (outgoingPairs H C i) missing=
      b*mass H.edges (fun e => invoice H C b e i) := by
  rw [←debit_mass_equals H C]
  unfold rowBill
  rw [←mass_add,←mass_scale]
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro e em
  exact Nat.sub_add_cancel (price e em i)

end BHPT.SmallCore.SafePairs.Native

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native ComplementaryFlow BipartiteCopies.Prescribed BlockEligibility

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable (used : List (Orientation.Arc (m+1+p)))
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable (l3 : 3≤Z.l) (room : Z.PanelRoom)

theorem outgoing_damage_cap (Fcap : Nat)
    (degree : ∀ i x,(Z.physicalDamage used).degree ((Z.regLoc i).toFun x)≤Fcap)
    (i : Fin Z.l) :
    mass (outgoingPairs (withoutCycle Z.l) C i) (Z.physicalDefect used)≤width n R*Fcap := by
  let H := withoutCycle Z.l
  have M := Z.missing_row_cap (Z.physicalNoncycle used) (Z.physicalDamage used) i
    (firstList H C i) ((directions H C).fwd i) Fcap
    (fun j m x y missing => by
      obtain ⟨e,em,a,b⟩ := (mem_firstList H C).mp m
      have ded := Z.edge_not_cycle em
      have nc : j≠cycPred i ∧ j≠cycSucc i := by
        rcases orientation H C e with z|z
        · rw [←a,←b,z.1,z.2]
          exact ded
        · rw [←a,←b,z.1,z.2]
          exact ⟨fun p => ded.2 (p.symm ▸ (cyc_succ_pred e.high).symm),
            fun p => ded.1 (p.symm ▸ (cyc_pred_succ e.high).symm)⟩
      have ij : i≠j := fun eq => source_ne_dest H C e (a.trans (eq.trans b.symm))
      exact (Z.exact_missing used ij nc.1 nc.2).mp missing) (degree i)
  have eq : mass (firstList H C i) (fun j => missingMass (Z.pairAvailable (Z.physicalNoncycle used) i j))=
      mass (outgoingPairs H C i) (Z.physicalDefect used) := by
    unfold firstList mass
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e em
    have h := ((mem_bucket ..).mp em).2
    change source H C e=i at h
    have h' : missingMass (Z.pairAvailable (Z.physicalNoncycle used) (source H C e) (dest H C e))=
        Z.physicalDefect used e := by
      unfold physicalDefect
      rcases orientation H C e with a|a
      · rw [a.1,a.2]
      · rw [a.1,a.2,Z.same_pair_missing _ e.low e.high]
    exact h ▸ h'
  exact eq ▸ M

theorem actual_residual_band {W : Fin Z.l→Int} (A : CycleChoice W (width n R)) (i : Fin Z.l) :
    let b := width n R
    let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
    let err := δ*t+(Z.allowance:Rat)
    (b:Rat)*(t-err)≤((Z.suffixPanel A l3 used room i).remainder.length:Rat) ∧
      ((Z.suffixPanel A l3 used room i).remainder.length:Rat)≤(b:Rat)*(t+err) := by
  dsimp only
  let P := Z.suffixPanel A l3 used room i
  let H := Z.suffixDemand A l3 used room i
  let b := width n R
  let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
  let err := δ*t+(Z.allowance:Rat)
  have band := P.remaining_degree
  change H.DegreeBand t (δ*t+(P.heads.length:Rat)) at band
  rw [show P.heads.length=Z.allowance from Z.cycle_heads_length i] at band
  have degrees := H.left_mass (List.finRange b) (List.nodup_finRange _)
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true (List.mem_finRange _)),List.length_finRange] at degrees
  change mass (List.finRange b) H.leftDegree=P.remainder.length at degrees
  have h := cast_mass_interval (List.finRange b) H.leftDegree (t-err) (t+err) (fun x _ => band.1 x)
  rw [degrees,List.length_finRange] at h
  exact h

include l3 room in
theorem actual_flow_row_error (Fcap rate : Nat) (baselineError : Rat) (b0 : 0<width n R)
    (damage : ∀ i x,(Z.physicalDamage used).degree ((Z.regLoc i).toFun x)≤Fcap)
    (price : ∀ e∈(withoutCycle Z.l).edges,∀ x,
      debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used) e x≤
        width n R*invoice (withoutCycle Z.l) C (width n R) e x)
    (baseline : ∀ i,
      let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
      let v := (width n R:Rat)*rowMass ((nativeShares (withoutCycle Z.l) q lo hi).row i)
        (nativeShares (withoutCycle Z.l) q lo hi).incBase
      t-baselineError≤v ∧ v≤t+baselineError)
    (budget : ∀ i : Fin Z.l,
      let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
      δ*t+(Z.allowance:Rat)+baselineError+(width n R:Rat)/25+(Z.l:Rat)/2+(Fcap:Rat)≤(rate:Rat))
    (A : CycleChoice (differences (Z.demandBeforeCycle used)
      (rowBill (withoutCycle Z.l) (width n R) (invoice (withoutCycle Z.l) C (width n R))
        (debitInvoice (withoutCycle Z.l) C (Z.physicalDefect used)))) (width n R))
    (fit : ∀ i,A.debit i≤Z.demandBeforeCycle used i) :
    ∀ i,-(rate:Int)≤A.correction i ∧ A.correction i≤(rate:Int) := by
  intro i
  let H := withoutCycle Z.l
  let S := nativeShares H q lo hi
  let V := S.row i
  let b := width n R
  let w := invoice H C b
  let h := debitInvoice H C (Z.physicalDefect used)
  let bmass := rowBill H b w h i
  let t := exactMean (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)
  let E := δ*t+(Z.allowance:Rat)
  let u := A.remaining i
  let d := mass (outgoingPairs H C i) (Z.physicalDefect used)
  let a := mass V (C.incRounded b)
  have bpos : 0<(b:Rat) := Rat.natCast_pos.mpr b0
  have ut : u=(Z.suffixPanel A l3 used room i).remainder.length := by
    have fit' := Z.suffix_demand_measured A l3 used room i
    unfold u CycleChoice.remaining
    omega
  have ur := Z.actual_residual_band used l3 room A i
  change (b:Rat)*(t-E)≤((Z.suffixPanel A l3 used room i).remainder.length:Rat) ∧
    ((Z.suffixPanel A l3 used room i).remainder.length:Rat)≤(b:Rat)*(t+E) at ur
  rw [←ut] at ur
  have rr := C.whole_round_error b V
  have dr := C.row_drift i
  have dr1 := Rat.mul_le_mul_of_nonneg_left dr.1 (Rat.le_of_lt bpos)
  have dr2 := Rat.mul_le_mul_of_nonneg_left dr.2 (Rat.le_of_lt bpos)
  have base := baseline i
  have rowLen : V.length≤Z.l := by
    unfold V S
    rw [row_degree H]
    exact native_row_upper H (w:=q) (lo:=lo) (hi:=hi) i
  have castLen := Rat.natCast_le_natCast.mpr rowLen
  have aLo : t-baselineError-(b:Rat)/25-(Z.l:Rat)/2≤(a:Rat) := by
    change _ ≤ (mass V (C.incRounded b):Rat)
    change (b:Rat)*(rowMass V S.incBase-1/25)≤(b:Rat)*rowMass V C.incFinal at dr1
    change t-baselineError≤(b:Rat)*rowMass V S.incBase ∧ _ at base
    grind
  have aHi : (a:Rat)≤t+baselineError+(b:Rat)/25+(Z.l:Rat)/2 := by
    change (mass V (C.incRounded b):Rat)≤_
    change (b:Rat)*rowMass V C.incFinal≤(b:Rat)*(rowMass V S.incBase+1/25) at dr2
    change _ ∧ (b:Rat)*rowMass V S.incBase≤t+baselineError at base
    grind
  have debt := Z.outgoing_damage_cap used C Fcap damage i
  change d≤b*Fcap at debt
  have castDebt := Rat.natCast_le_natCast.mpr debt
  push_cast at castDebt
  have full := congrArg (fun x : Nat => (x:Rat)) (rounded_bill_invoice H C b (Z.physicalDefect used) i price)
  push_cast at full
  rw [rounded_bill_mass H C] at full
  change (bmass:Rat)+(d:Rat)=(b:Rat)*(a:Rat) at full
  have aa := Rat.mul_le_mul_of_nonneg_left aLo (Rat.le_of_lt bpos)
  have zz := Rat.mul_le_mul_of_nonneg_left aHi (Rat.le_of_lt bpos)
  have payEq := congrArg (fun x : Int => (x:Rat)) (A.correction_exact fit i)
  push_cast at payEq
  change (b:Rat)*(A.correction i:Rat)=(u:Rat)-(bmass:Rat) at payEq
  have bud := budget i
  change E+baselineError+(b:Rat)/25+(Z.l:Rat)/2+(Fcap:Rat)≤(rate:Rat) at bud
  have bud' := Rat.mul_le_mul_of_nonneg_left bud (Rat.le_of_lt bpos)
  have negNonneg : 0≤(d:Rat) := Rat.natCast_nonneg
  have left : (b:Rat)*(-(rate:Rat))≤(b:Rat)*(A.correction i:Rat) := by grind
  have right : (b:Rat)*(A.correction i:Rat)≤(b:Rat)*(rate:Rat) := by grind
  have l := Rat.le_of_mul_le_mul_left left bpos
  have r := Rat.le_of_mul_le_mul_left right bpos
  exact ⟨Rat.intCast_le_intCast.mp (by push_cast;exact l),Rat.intCast_le_intCast.mp (by push_cast;exact r)⟩

end BHPT.SmallCore.Regular.Layout
