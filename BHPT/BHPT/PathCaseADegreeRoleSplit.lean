module
public import BHPT.PathCaseADegreeRate
public import BHPT.PathCaseP2MarkedCensus

@[expose] public section

/-! The actual heterogeneous matched degree can reuse the old
weighted-ordinary and newly uniform marked-slot censuses.  A true
terminal mark is charged once, as degree one; every unmarked site
uses the unchanged ideal law and the already measured priced role. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def plainPathDegree : B.Field Rat := fun a x =>
  if B.tagged M a x then 0 else (localDegree (B.job a) x:Rat)

theorem plain_path_coeffs : B.coefficients (B.plainPathDegree M) := by
  intro a x
  have b := B.degree_coeffs a x
  unfold plainPathDegree
  split
  · have w : 0≤((B.job a).siteWeight x:Rat) := Rat.natCast_nonneg
    exact ⟨by grind,w⟩
  · exact b

noncomputable def pathSelectedByGuest (z : Fin v) :=
  ((List.finRange g).map fun i => B.actual i z (B.plainPathDegree M)+B.markedLive M i z).sum

theorem fractional_role_split (live : B.Current M)
    (markLeaf : ∀ a x,B.tagged M a x=true→localDegree (B.job a) x=1)
    (err0 : 0≤B.pathRoleError) (z : Fin v) :
    Box ((v:Rat)*(B.pathDegreePrice M z-B.pathSelectedByGuest M z))
      (B.allDegreeWeight*(B.pathRoleError+B.pathRoleError)) := by
  let A := B.policyAt M false
  let E := B.pathRoleError+B.pathRoleError
  let W (a : Fin D.jobs.length) (x : Fin (B.job a).free) : Rat := localDegree (B.job a) x
  let f (a : Fin D.jobs.length) (x : Fin (B.job a).free) :=
    (A.menu a).role B.status B.tape x z
  let obs (a : Fin D.jobs.length) (x : Fin (B.job a).free) :=
    B.plainPathDegree M a x*(B.program.menu a).role B.status B.tape x z+
      indicator (B.tagged M a x)*f a x
  have ge : 0≤E := Rat.add_nonneg err0 err0
  have point (a : Fin D.jobs.length) (x : Fin (B.job a).free) :
      Box ((v:Rat)*(W a x*f a x-obs a x)) (W a x*E) := by
    by_cases h : B.tagged M a x=true
    · have t := markLeaf a x h
      change localDegree (B.job a) x=1 at t
      simp only [obs,plainPathDegree,h,ite_true,Rat.zero_mul,indicator,Rat.one_mul,Rat.zero_add,W,t]
      simp only [Rat.natCast_ofNat,Rat.one_mul,Rat.sub_self,Rat.mul_zero]
      exact ⟨by grind,ge⟩
    · have h' : (M a).marked x.val=false := Bool.eq_false_iff.mpr h
      have j := (B.cell a).unaffected_site (M a) B.window (B.admitted a) (live a) B.rate x z h'
      have w0 : 0≤W a x := Rat.natCast_nonneg
      have weigh : Box (W a x) (W a x) := ⟨by grind,Rat.le_refl⟩
      have b := weigh.mul j
      change Box (W a x*((v:Rat)*(f a x-(B.program.menu a).role B.status B.tape x z))) _ at b
      simp only [obs,plainPathDegree,h,Bool.false_eq_true,ite_false,indicator,Rat.zero_mul,Rat.add_zero]
      have eq : W a x*((v:Rat)*(f a x-(B.program.menu a).role B.status B.tape x z)) =
          (v:Rat)*(W a x*f a x-W a x*(B.program.menu a).role B.status B.tape x z) := by
        simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg]
        grind
      rwa [eq] at b
  have part (a : Fin D.jobs.length) :
      Box ((v:Rat)*(((List.finRange (B.job a).free).map fun x=>W a x*f a x).sum-
        ((List.finRange (B.job a).free).map (obs a)).sum))
        (((List.finRange (B.job a).free).map (W a)).sum*E) := by
    rw [←rat_sum_map_sub,←rat_sum_map_scale,Rat.mul_comm _ E,←rat_sum_map_scale]
    exact sum_box _ _ _ (fun x _ => by simpa only [Rat.mul_comm E] using point a x)
  have exactObs : B.pathSelectedByGuest M z =
      ((List.finRange D.jobs.length).map fun a => ((List.finRange (B.job a).free).map (obs a)).sum).sum := by
    unfold pathSelectedByGuest actual markedLive
    rw [←all_guests]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold total
    rw [←rat_sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [←rat_sum_map_add]
  rw [exactObs]
  change Box ((v:Rat)*(((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (B.job a).free).map fun x => W a x*f a x).sum).sum-
    ((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (B.job a).free).map (obs a)).sum).sum))
    (((List.finRange D.jobs.length).map fun a => ((List.finRange (B.job a).free).map (W a)).sum).sum*E)
  rw [←rat_sum_map_sub,←rat_sum_map_scale,Rat.mul_comm _ E,←rat_sum_map_scale]
  exact sum_box _ _ _ (fun a _ => by simpa only [Rat.mul_comm E] using part a)

end BHPT.AtomPrep.PinMerge.BulkBoard
