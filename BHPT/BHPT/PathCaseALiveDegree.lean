module
public import BHPT.PathCaseADegreeCensor
public import BHPT.PathCaseADegreeJoined
public import BHPT.TerminalOrdinaryFullBill

@[expose] public section

/-! Pay the geometric lower bound with the same-read slot observer,
banked read estimates, and matched ordinary watch. Primary contact
payment and retained marked degree are each charged exactly once. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition PathCase
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} {η : Rat}
variable (B : BulkBoard R v c) (M : B.Changes)

theorem live_degree_quote (y : Fin v)
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v)
    (guests : g≤2*v)
    (A : U.Scaffold v) (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    (W E : Nat) (W0 : 0<W) (amp : B.amp≤(E:Rat))
    (size : 3*W*E*((A.bound.fixedDegree+1)^B.reach+A.columnCap)≤v)
    (err0 : 0≤B.pathRoleError)
    (sourceFee slotRate bankFee : Rat)
    (source : B.sourcePlan (fun _=>1) y/(v:Rat)-sourceFee≤B.primaryCount y)
    (paint : Box (B.pathTwoPartPlan M y-(B.pathOrdinaryNominal M y-B.pathDegreeErase M y))
      (((v:Rat)*(v:Rat))*slotRate))
    (watch : Box ((v:Rat)*B.pathDegreePrice M y-B.pathTwoPartPlan M y)
      (B.allDegreeWeight*(B.pathRoleError+B.pathRoleError)+bankFee)) :
    (B.pathOrdinaryNominal M y+B.sourcePlan (fun _=>1) y)/(v:Rat) -
      (sourceFee+(v:Rat)/(W:Rat)+(slotRate+12*B.pathRoleError)*(v:Rat)+bankFee/(v:Rat))≤
      (B.contacts y:Rat)+B.pathDegreePrice M y := by
  let N : Rat := v
  let R₀ := B.pathRoleError
  let X := B.pathOrdinaryNominal M y
  let Z := B.sourcePlan (fun _=>1) y
  let D₀ := B.pathDegreeErase M y
  let G := B.pathTwoPartPlan M y
  let P := B.pathDegreePrice M y
  have vp : 0<N := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have iv := Rat.le_of_lt (Rat.inv_pos.mpr vp)
  have nv := Rat.mul_inv_cancel N (Rat.ne_of_gt vp)
  have d := B.path_erase_scaled M A palette roster cost within y W E W0 amp size
  have s := B.paid_primary_contact cost y sourceFee source
  change Z/N-sourceFee≤(B.contacts y:Rat) at s
  change D₀/N≤N/(W:Rat) at d
  change Box (G-(X-D₀)) (N*N*slotRate) at paint
  change Box (N*P-G) (B.allDegreeWeight*(R₀+R₀)+bankFee) at watch
  have p := Rat.mul_le_mul_of_nonneg_right paint.1 iv
  have w := Rat.mul_le_mul_of_nonneg_right watch.1 iv
  have e := Rat.mul_le_mul_of_nonneg_right (B.all_degree_weight_cap cost within guests) (show 0≤R₀+R₀ from Rat.add_nonneg err0 err0)
  have r := Rat.mul_le_mul_of_nonneg_right e iv
  change (X+Z)/N-(sourceFee+N/(W:Rat)+(slotRate+12*R₀)*N+bankFee/N)≤(B.contacts y:Rat)+P
  simp only [Rat.div_def,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul] at p w r s d ⊢
  have pn : N*N*slotRate*N⁻¹=N*slotRate := by
    calc
      _ = (N*N⁻¹)*(N*slotRate) := by grind
      _ = _ := by rw [nv,Rat.one_mul]
  have pw : N*P*N⁻¹=P := by
    rw [Rat.mul_comm N P,Rat.mul_assoc,nv,Rat.mul_one]
  have rn : 6*N*N*(R₀+R₀)*N⁻¹=12*R₀*N := by
    calc
      _ = (N*N⁻¹)*(12*R₀*N) := by grind
      _ = _ := by rw [nv,Rat.one_mul]
  rw [pn] at p
  rw [pw] at w
  rw [rn] at r
  grind

theorem measured_path_incidence {keep : NativePort v g→Bool} {tests : List (BulkWatch B.job)}
    (Q : B.Built M keep (B.withDegrees tests) η) (y : Fin v) :
    (B.contacts y:Rat)+B.pathDegreePrice M y-η*(v:Rat) ≤
      (edgeIncidence y ((R.pay Q.paid).choices.flatMap AtomChoice.edges):Rat) := by
  have h := (B.measured_path_degree M Q y).1
  have eq : edgeIncidence y ((R.pay Q.paid).choices.flatMap AtomChoice.edges) =
      count ((R.pay Q.paid).choices.flatMap AtomChoice.edges) (fun f=>backupTouches f y) := by
    unfold edgeIncidence Binary.count
    apply congrArg List.length
    apply congrArg (List.filter · _)
    funext f
    unfold Graph.incident backupTouches
    by_cases h : y=f.low
    · simp [h]
    by_cases j : y=f.high
    · simp [j]
    simp [h,j,Ne.symm h,Ne.symm j]
  rw [eq]
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
