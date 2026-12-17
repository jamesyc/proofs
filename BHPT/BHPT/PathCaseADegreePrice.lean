module
public import BHPT.PathCaseADegreeWatch

@[expose] public section

/-! Each normal/marked site uses the actual conditional menu kernel.
Keep the tested gate and color toll in the forecast, rather than
assuming independence of guest masks or the two endpoint prices. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} {η : Rat}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathAsk (a : Fin D.jobs.length) (x : Fin (B.job a).free) (z : Fin v) :=
  let L := B.cell a
  let X := single (B.job a).free x.val z
  L.ask B.status B.tape X ((M a).unitPrice L.trials X (L.root.start L.trials.order_pos))

noncomputable def pathAskDegree (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x => (localDegree (B.job a) x:Rat)*B.pathAsk M a x z).sum).sum

noncomputable def allDegreeWeight :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x => (localDegree (B.job a) x:Rat)).sum).sum

noncomputable def pathRoleError := roleError K B.amp B.floor B.δ B.error B.ε B.μ

theorem path_ask_site (live : B.Current M) (a : Fin D.jobs.length)
    (x : Fin (B.job a).free) (z : Fin v) :
    Box ((v:Rat)*((B.policyAt M false).menu a).role B.status B.tape x z-B.pathAsk M a x z)
      B.pathRoleError := by
  let L := B.cell a
  obtain ⟨len,once⟩ := single_size (B.job a).free _ z x.isLt
  have h := L.price_new (M a) B.window (live a) B.rate _ len (by rw [once]; simp)
  rw [once,List.length_singleton,Rat.pow_one] at h
  exact h

theorem path_ask_degree (live : B.Current M) (z : Fin v) :
    Box ((v:Rat)*B.pathDegreePrice M z-B.pathAskDegree M z) (B.allDegreeWeight*B.pathRoleError) := by
  let A := B.policyAt M false
  let E := B.pathRoleError
  let W (a : Fin D.jobs.length) (x : Fin (B.job a).free) : Rat := localDegree (B.job a) x
  let f (a : Fin D.jobs.length) (x : Fin (B.job a).free) := (A.menu a).role B.status B.tape x z
  let q (a : Fin D.jobs.length) (x : Fin (B.job a).free) := B.pathAsk M a x z
  have point (a : Fin D.jobs.length) (x : Fin (B.job a).free) :
      Box ((v:Rat)*(W a x*f a x)-W a x*q a x) (W a x*E) := by
    have wp : 0≤W a x := Rat.natCast_nonneg
    have wbox : Box (W a x) (W a x) := ⟨by grind,Rat.le_refl⟩
    have h := wbox.mul (B.path_ask_site M live a x z)
    have eq : W a x*((v:Rat)*f a x-q a x)=(v:Rat)*(W a x*f a x)-W a x*q a x := by
      simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg]
      grind
    change Box (W a x*((v:Rat)*f a x-q a x)) _ at h
    rwa [eq] at h
  have block (a : Fin D.jobs.length) :
      Box ((v:Rat)*((List.finRange (B.job a).free).map fun x => W a x*f a x).sum-
        ((List.finRange (B.job a).free).map fun x => W a x*q a x).sum)
        (((List.finRange (B.job a).free).map fun x => W a x).sum*E) := by
    rw [←rat_sum_map_scale,←rat_sum_map_sub,Rat.mul_comm _ E,←rat_sum_map_scale]
    exact sum_box _ _ _ (fun x _ => by simpa only [Rat.mul_comm E] using point a x)
  change Box ((v:Rat)*((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (B.job a).free).map fun x => W a x*f a x).sum).sum -
      ((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (B.job a).free).map fun x => W a x*q a x).sum).sum)
    (((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (B.job a).free).map fun x => W a x).sum).sum*E)
  rw [←rat_sum_map_scale,←rat_sum_map_sub,Rat.mul_comm _ E,←rat_sum_map_scale]
  exact sum_box _ _ _ (fun a _ => by simpa only [Rat.mul_comm E] using block a)

theorem measured_path_degree_quoted (live : B.Current M)
    {keep : NativePort v g→Bool} {tests : List (BulkWatch B.job)} (Q : B.Built M keep (B.withDegrees tests) η)
    (z : Fin v) :
    Box ((v:Rat)*(count ((R.pay Q.paid).choices.flatMap AtomChoice.edges)
      (fun f => backupTouches f z):Rat)-((v:Rat)*(B.contacts z:Rat)+B.pathAskDegree M z))
      ((v:Rat)*(η*(v:Rat))+B.allDegreeWeight*B.pathRoleError) := by
  have vbox : Box (v:Rat) (v:Rat) := ⟨by have h : (0:Rat)≤(v:Rat) := Rat.natCast_nonneg; grind,Rat.le_refl⟩
  have t := (vbox.mul (B.measured_path_degree M Q z)).add (B.path_ask_degree M live z)
  have eq (p h q Q : Rat) : (v:Rat)*(p-(h+q))+((v:Rat)*q-Q)=(v:Rat)*p-((v:Rat)*h+Q) := by
    simp only [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,Rat.neg_add]
    grind
  rwa [eq] at t

end BHPT.AtomPrep.PinMerge.BulkBoard
