module
public import BHPT.PathCaseP2MarkedCensus
public import BHPT.AtomBulkFinishErasure

@[expose] public section

/-! Column omissions on the usable slot shore reduce to preannounced
small-set queries for the actual primary, secondary and predecessor
addresses. A primary obstruction is genuinely additional in P2. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition.Expansion
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

open scoped Classical in
theorem marked_omit_on_shore (early : B.Earlier) (i : Fin g) (y : Fin v)
    (usable : B.ground.common i [y]) (a : Fin D.jobs.length) (ha : a∈D.atGuest i)
    (x : Fin (B.job a).free) (h : B.passed M a x y=false)
    (m : B.tagged M a x=true) :
    R.lost i (B.label i) (nearAt B.ground) y a ∨
      ∃ p∈R.port i .primary a,nearAt B.ground (B.label i p) y=true := by
  have guest : (B.job a).guest=i := B.here ha
  have hi : (D.job a).1=i := guest
  have fail : ¬ (B.ground.front (B.cell a).root [y] ∧
      (priorFar (rosterHome B.bank.roster) B.reach (B.prior a) [y] ∧
        B.ground.later (B.cell a).root [y])) := by
    intro both
    have j := B.sparse.earlier_split B.bank.roster B.reach (B.prior a) [y] (B.cell a).root
    rw [guest] at j
    have l := j.mpr ⟨usable,both.2.1,both.1,both.2.2⟩
    have u : ((B.cell a).ground.exclusions (B.job a)).pass [y]=true := by
      rw [B.space]
      exact l
    exact Bool.false_ne_true ((show true=false by simpa only [passed,m,u,Bool.true_and] using h).symm)
  by_cases primary : B.ground.front (B.cell a).root [y]
  · have lost : ¬(priorFar (rosterHome B.bank.roster) B.reach (R.prior B.label a) [y] ∧
        B.ground.later (R.rooted B.label B.slots B.edges a) [y]) := by
      intro must
      apply fail
      refine ⟨primary,?_⟩
      rw [show B.prior=R.prior B.label from early,B.shape]
      exact must
    have e := (R.lostBy_true B.label B.slots B.edges B.ground a [y]).mpr lost
    obtain ⟨q,hq,z⟩ := R.lostBy_upper B.label B.ground a [y] e
    rw [List.mem_singleton] at hq
    subst q
    exact .inl (hi ▸ z)
  · right
    have hp : ∃ positive : 0<(B.job a).fixed,
        y∈B.ground.banned (.inl ((B.job a).anchor ((B.cell a).root.primaryIndex positive))) := by
      apply Classical.byContradiction
      intro no
      apply primary
      intro positive z hz
      rw [List.mem_singleton.mp hz]
      exact fun e=>no ⟨positive,e⟩
    obtain ⟨positive,hit⟩ := hp
    obtain ⟨p,port,eq⟩ := B.start_eq a positive
    have q : (B.cell a).root.start (B.cell a).trials.order_pos =
        (B.job a).anchor ((B.cell a).root.primaryIndex positive) := by
      rw [RootedBulk.start,dite_eq_left positive]
    rw [←q,eq] at hit
    cases hi
    exact ⟨p,port.symm ▸ List.mem_singleton_self p,decide_eq_true hit⟩

def primaryNear (i : Fin g) (y : Fin v) (a : Fin D.jobs.length) : Prop :=
  ∃ p∈R.port i .primary a,nearAt B.ground (B.label i p) y=true

noncomputable def omittedNat (a : Fin D.jobs.length) (x : Fin (B.job a).free) (y : Fin v) : Nat :=
  if B.tagged M a x && !(B.passed M a x y) then 1 else 0

theorem omitted_nat_eq (i : Fin g) (y : Fin v) :
    B.markedOmitted M i y=(B.volume i (fun a x=>B.omittedNat M a x y):Rat) := by
  unfold markedOmitted volume total
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,omittedNat,indicator]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  split <;> rfl

open scoped Classical in
theorem marked_omission_charge (early : B.Earlier) (i : Fin g) (y : Fin v)
    (usable : B.ground.common i [y]) (cost : D.Costed w N limit) :
    B.volume i (fun a x=>B.omittedNat M a x y) ≤
      B.lost i y + R.seen i .primary [] (fun a=>(B.job a).rowWeight) (B.label i) (nearAt B.ground) y := by
  let paid (a : Fin D.jobs.length) := (B.job a).rowWeight
  let p (a : Fin D.jobs.length) := B.primaryNear i y a
  let late (a : Fin D.jobs.length) := R.lost i (B.label i) (nearAt B.ground) y a
  have main : B.volume i (fun a x=>B.omittedNat M a x y) ≤
      ((D.atGuest i).map (fun a=>if late a then paid a else 0)).sum +
      ((D.atGuest i).map (fun a=>if p a then paid a else 0)).sum := by
    rw [←Graph.sum_map_add]
    apply DegreeLedger.sum_map_le
    intro a ha
    have cap : ((List.finRange (B.job a).free).map (fun x=>B.omittedNat M a x y)).sum≤paid a := by
      apply DegreeLedger.sum_map_le
      intro x _
      unfold omittedNat AtomTemplate.siteWeight
      split <;> omega
    by_cases later : late a
    · simp only [later,ite_true]
      exact Nat.le_trans cap (Nat.le_add_right ..)
    by_cases primary : p a
    · simp only [later,primary,ite_true,ite_false,Nat.zero_add]; exact cap
    · simp only [later,primary,ite_false,Nat.zero_add]
      rw [←Nat.zero_mul ((List.finRange (B.job a).free).length),←DegreeLedger.sum_map_const]
      apply DegreeLedger.sum_map_le
      intro x _
      unfold omittedNat
      split
      · rename_i q
        rw [Bool.and_eq_true] at q
        have z : B.passed M a x y=false := by
          cases e : B.passed M a x y
          · rfl
          · simp [e] at q
        exact False.elim ((B.marked_omit_on_shore M early i y usable a ha x z q.1).elim later primary)
      · exact Nat.le_refl _
  apply Nat.le_trans main
  apply Nat.add_le_add (Nat.le_refl (B.lost i y))
  apply R.loss_to_due cost i .primary [] paid (B.label i) (fun z => nearAt B.ground z y) p
  intro a _ ha
  rw [R.roster_here]
  exact ha

theorem marked_omission_columns (early : B.Earlier)
    (cost : D.Costed w N limit) (dom : D.Recrop U)
    {cap : Nat} (mask : U.SmallCapture B.radius cap B.label) (sparse : B.Sparse)
    (I : List (Fin g)) (nd : I.Nodup) (y : Fin v)
    (usable : ∀ i∈I,B.ground.common i [y]) :
    (I.map (fun i=>B.volume i (fun a x=>B.omittedNat M a x y))).sum≤3*cap := by
  let paid a := (B.job a).rowWeight
  let near := nearAt B.ground
  let total (i : Fin g) := B.lost i y + R.seen i .primary [] paid (B.label i) near y
  have a := DegreeLedger.sum_map_le I _ total
    (fun i hi=>B.marked_omission_charge M early i y (usable i hi) cost)
  have rest : (I.map total).sum≤((List.finRange g).map total).sum := by
    classical
    let J := (List.finRange g).filter (fun i=>decide (i∈I))
    have perm : I.Perm J := (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange g).filter _)).mpr
      (fun i=>by simp)
    have h : (I.map total).sum=(J.map total).sum := by
      have e := rat_sum_perm perm (fun i=>(total i:Rat))
      apply Rat.natCast_inj.mp
      simpa only [PinColor.cast_sum_nat,List.map_map,Function.comp_def] using e
    rw [h]
    change (((List.finRange g).filter (fun i=>decide (i∈I))).map total).sum≤_
    rw [Tariff.filter]
    exact DegreeLedger.sum_map_le _ _ _ (fun i _=>by split <;> omega)
  have left := B.loss_column sparse cost dom mask y
  have right : ((List.finRange g).map (fun i=>R.seen i .primary [] paid (B.label i) near y)).sum≤cap := by
    apply Nat.le_trans _ (mask.at_ball [] (by decide) near y (B.column_ball sparse y))
    apply DegreeLedger.sum_map_le
    intro i _
    apply dom.receipt cost R i .primary [] paid
    intro a ma
    exact D.allowance_actual R B.label B.slots B.edges ma
  apply Nat.le_trans a (Nat.le_trans rest _)
  rw [show ((List.finRange g).map total).sum=
    ((List.finRange g).map (B.lost · y)).sum +
      ((List.finRange g).map (fun i=>R.seen i .primary [] paid (B.label i) near y)).sum
      from Graph.sum_map_add ..]
  omega

end BHPT.AtomPrep.PinMerge.BulkBoard
