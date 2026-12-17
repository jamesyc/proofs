module
public import BHPT.TerminalOrdinaryEnroll
public import BHPT.PathCaseP2CanonicalSpurs

@[expose] public section

/-! Register true degree watches on the *changed* ordinary menu.
The generic S proof enrolled only noChanges, which would not observe
the P endpoint-uniformized sampling law. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat}
variable (B : BulkBoard R v c) (M : B.Changes) {C h n d b t : Nat} {u η : Rat}

theorem enroll_path_degrees (tests : List (BulkWatch B.job))
    (base : B.Ready M C h n d b t u η tests)
    (order : 2≤v) (power : 1≤d) (rate : ((K+1:Nat):Rat)≤u)
    (size : bulkPaidCutoff K c (d+1) C h B.amp B.floor B.ε B.μ u η≤v) :
    B.Ready M C h n (d+1) b t u η (B.withDegrees tests) := by
  refine { base with cutoff := size, meter := ?_, many := ?_ }
  · intro W m
    rcases List.mem_append.mp m with p|p
    · exact base.meter W p
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp p
    exact B.degree_tariff rate y
  · rw [withDegrees,List.length_append,List.length_map,List.length_finRange,Nat.pow_succ]
    have a : v≤v^d := by simpa using Nat.pow_le_pow_right base.pos power
    have q := Nat.mul_le_mul_left (v^d) order
    have h₀ := base.many
    omega

noncomputable def pathDegreePrice (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x =>
      (localDegree (B.job a) x:Rat)*((B.policyAt M false).menu a).role B.status B.tape x z).sum).sum

theorem pathDegree_mean (z : Fin v) :
    B.watchMean M (B.degreeWatch z)=B.pathDegreePrice M z := by
  let A := B.policyAt M false
  have support : (Stripe.column z).holds (B.incidence z) := by
    intro a x y h
    apply (Stripe.at_column z _).mpr
    apply Classical.byContradiction
    intro ne
    exact h (by simp [incidence,incidenceValue,ne])
  change (scored (.column z) (B.incidence z)).mean (A.live B.status B.tape)
    (A.normalized B.status B.tape)=_
  rw [A.scored_prediction B.status B.tape _ _ support]
  unfold pathDegreePrice
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange z)
    (fun y => ((List.finRange (B.job a).free).map fun x =>
      (localDegree (B.job a) x:Rat)*(A.menu a).role B.status B.tape x y).sum))
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  by_cases e : y=z
  · simp [incidence,incidenceValue,e]
  · simp [incidence,incidenceValue,e,rat_sum_const]

theorem measured_path_degree {keep : NativePort v g→Bool} {tests : List (BulkWatch B.job)}
    (Q : B.Built M keep (B.withDegrees tests) η) (z : Fin v) :
    Box ((count ((R.pay Q.paid).choices.flatMap AtomChoice.edges)
      (fun f => backupTouches f z):Rat) - ((B.contacts z:Rat)+B.pathDegreePrice M z)) (η*(v:Rat)) := by
  have support : (Stripe.column z).holds (B.incidence z) := by
    intro a x y h
    apply (Stripe.at_column z _).mpr
    apply Classical.byContradiction
    intro ne
    exact h (by simp [incidence,incidenceValue,ne])
  have got := Q.watch (B.degreeWatch z) (B.degree_mem tests z)
  rw [B.pathDegree_mean] at got
  change Box ((B.scoreWatch (.column z) (B.incidence z)).cost Q.paid.choices -
    B.pathDegreePrice M z) _ at got
  rw [B.score_value _ _ support] at got
  rw [B.native_paid,B.degree_paid]
  have eq : B.scorePaid Q.paid (B.incidence z)+(B.contacts z:Rat)-((B.contacts z:Rat)+B.pathDegreePrice M z)=
      B.scorePaid Q.paid (B.incidence z)-B.pathDegreePrice M z := by grind
  rwa [eq]

end BHPT.AtomPrep.PinMerge.BulkBoard
