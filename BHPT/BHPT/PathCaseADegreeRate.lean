module
public import BHPT.PathCaseADegreePrice

@[expose] public section

/-! Summed rate: after dividing by the actual N in the normalized
watch there is a linear cost, never an extra hidden factor in K. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} {η : Rat}
variable (B : BulkBoard R v c) (M : B.Changes)

theorem all_degree_weight_cap (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (guests : g≤2*v) :
    B.allDegreeWeight≤6*(v:Rat)*(v:Rat) := by
  unfold allDegreeWeight
  rw [←all_guests]
  have h (i : Fin g) :
      ((D.atGuest i).map (fun a =>
        ((List.finRange (B.job a).free).map fun x => (localDegree (B.job a) x:Rat)).sum)).sum ≤
      3*(v:Rat) := by
    have b := B.volume_cap cost (within i) (fun a x => localDegree (B.job a) x)
      (fun a x => by unfold localDegree AtomTemplate.siteWeight; omega)
    have t := Rat.natCast_le_natCast.mpr b
    unfold volume at t
    simpa only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,Rat.natCast_mul,Rat.natCast_ofNat] using t
  have s := rat_sum_map_le (List.finRange g) _ (fun _ => 3*(v:Rat)) (fun i _ => h i)
  rw [rat_sum_const,List.length_finRange] at s
  have t := Rat.natCast_le_natCast.mpr guests
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at t
  refine Rat.le_trans s ?_
  have e := Rat.mul_le_mul_of_nonneg_right t (Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.natCast_nonneg (a:=v)))
  have q : (2*(v:Rat))*(3*(v:Rat))=6*(v:Rat)*(v:Rat) := by grind
  rw [q] at e
  exact e

theorem quoted_linear_rate (live : B.Current M)
    {keep : NativePort v g→Bool} {tests : List (BulkWatch B.job)} (Q : B.Built M keep (B.withDegrees tests) η)
    (cost : D.Costed w v limit) (within : ∀ i,(F i).order≤v) (guests : g≤2*v)
    (err0 : 0≤B.pathRoleError) (z : Fin v) :
    Box ((count ((R.pay Q.paid).choices.flatMap AtomChoice.edges)
      (fun f => backupTouches f z):Rat)-((B.contacts z:Rat)+B.pathAskDegree M z/(v:Rat)))
      ((η+6*B.pathRoleError)*(v:Rat)) := by
  let N : Rat := v
  have nz : 0<N := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt z.isLt)
  have n0 := Rat.le_of_lt nz
  have fee := Rat.mul_le_mul_of_nonneg_right (B.all_degree_weight_cap cost within guests) err0
  have quote := B.measured_path_degree_quoted M live Q z
  let d : Rat := count ((R.pay Q.paid).choices.flatMap AtomChoice.edges) (fun f => backupTouches f z)
  let h : Rat := B.contacts z
  let q : Rat := B.pathAskDegree M z
  let e := B.pathRoleError
  change Box (N*d-(N*h+q)) (N*(η*N)+B.allDegreeWeight*e) at quote
  have eq : (d-(h+q/N))*N=N*d-(N*h+q) := by
    have cn := Rat.div_mul_cancel (a:=q) (Rat.ne_of_gt nz)
    simp only [Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul,Rat.neg_add]
    grind
  have charge : N*(η*N)+B.allDegreeWeight*e≤((η+6*e)*N)*N := by
    change B.allDegreeWeight*e≤6*N*N*e at fee
    simp only [Rat.add_mul]
    grind
  have u := quote.weaken charge
  rw [←eq] at u
  change Box (d-(h+q/N)) ((η+6*e)*N)
  constructor
  · have l := u.1
    rw [←Rat.neg_mul] at l
    exact Rat.le_of_mul_le_mul_right l nz
  · exact Rat.le_of_mul_le_mul_right u.2 nz

end BHPT.AtomPrep.PinMerge.BulkBoard
