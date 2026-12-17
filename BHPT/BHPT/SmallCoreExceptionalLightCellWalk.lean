module
public import BHPT.SmallCoreAssistedChronology
public import BHPT.SmallCoreCapacity

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted

private theorem cell_loss (Q A C : List (Fin w)) (qND : Q.Nodup) (aND : A.Nodup) (cND : C.Nodup)
    (aSub : A⊆Q) (cSub : C⊆Q) (loss : Nat) (most : Q.length≤A.length+loss) :
    C.length≤(A.filter (fun x=>decide (x∈C))).length+loss := by
  let a := fun x : Fin w=>decide (x∈A)
  let c := fun x : Fin w=>decide (x∈C)
  have same : (Q.filter a).Perm A := by
    apply (List.perm_ext_iff_of_nodup (qND.filter _) aND).mpr
    intro x
    simp only [a,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hm=>⟨aSub hm,hm⟩⟩
  have lossQ : (Q.filter (fun x=>!a x)).length≤loss := by
    have t := Graph.length_filter_split Q a
    rw [same.length_eq] at t
    omega
  have bSub : C.filter (fun x=>!a x)⊆Q.filter (fun x=>!a x) := by
    intro x h
    exact List.mem_filter.mpr ⟨cSub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩
  have badND : (C.filter (fun x=>!a x)).Nodup := cND.filter _
  have lossC := Nat.le_trans (badND.length_le_of_subset bSub) lossQ
  have both : (C.filter a).Perm (A.filter c) := by
    apply (List.perm_ext_iff_of_nodup (cND.filter _) (aND.filter _)).mpr
    intro x
    simp only [a,c,List.mem_filter,decide_eq_true_eq,And.comm]
  have t := Graph.length_filter_split C a
  rw [both.length_eq] at t
  exact t ▸ Nat.add_le_add_left lossC _

/-- Every physical selected move is admitted only in its named cell. -/
def inCells {T : Tree} {H : Graph w} (cell : Fin T.order→List (Fin w)) :
    {L : List (Fin T.order)}→{f : PartialEmbedding T.graph H L}→
    {steps : List (CoreMove T.order)}→CoreRun T H L f steps→Prop
  | _,_,_,.finish => True
  | _,_,_,.donor _ _ _ _ _ next => inCells cell next
  | _,_,_,.center x A _ _ _ _ next => A⊆cell x ∧ ∀ a,inCells cell (next a)

/-- In the lower-drift audit the menu must be the complete current
legal cell, not some convenient subset with the same size. -/
def cellExact {T : Tree} {H : Graph w} (Q qBan : List (Fin w)) (cell : Fin T.order→List (Fin w)) :
    {L : List (Fin T.order)}→{f : PartialEmbedding T.graph H L}→
    {steps : List (CoreMove T.order)}→CoreRun T H L f steps→Prop
  | _,_,_,.finish => True
  | _,_,_,.donor _ _ _ _ _ next => cellExact Q qBan cell next
  | _,f,_,.center x A _ _ _ _ next =>
    A=(centerChoices f x Q qBan).filter (fun y=>decide (y∈cell x)) ∧
      ∀ a,cellExact Q qBan cell (next a)

/-- Cut the genuine whole-Q native law down to the named cells.
All live choices retain their original continuations and physical
adjacency, and every conditional denominator meets the cell floor. -/
theorem restrict_native_cells {T : Tree} {H : Graph w}
    {L : List (Fin T.order)} {f : PartialEmbedding T.graph H L} {steps : List (CoreMove T.order)}
    (R : CoreRun T H L f steps) (Q W qBan wBan : List (Fin w))
    (cell : Fin T.order→List (Fin w)) (full floor loss : Nat)
    (pos : 0<floor) (qND : Q.Nodup) (cellND : ∀ x,(cell x).Nodup)
    (sub : ∀ x,cell x⊆Q) (stock : Q.length≤full+loss) (space : ∀ x,floor+loss≤(cell x).length)
    (old : R.localStock Q full) (geo : R.addresses Q W qBan wBan) (all : R.exactCenters Q qBan) :
    ∃ S : CoreRun T H L f steps,S.localStock Q floor ∧ S.addresses Q W qBan wBan ∧
      inCells cell S ∧ cellExact Q qBan cell S := by
  induction R with
  | finish => exact ⟨.finish,trivial,trivial,trivial,trivial⟩
  | donor x a new free edges next ih =>
    obtain ⟨S,localStock,loc,chosen,complete⟩ := ih old geo.2 all
    exact ⟨.donor x a new free edges S,localStock,⟨geo.1,loc⟩,chosen,complete⟩
  | @center L f rest x A new positive nd okay next ih =>
    let B := A.filter (fun y=>decide (y∈cell x))
    have many : floor≤B.length := by
      have cap := cell_loss Q A (cell x) qND nd (cellND x) old.2.1 (sub x) loss
        (Nat.le_trans stock (Nat.add_le_add_right old.1 _))
      have room := space x
      change (cell x).length≤B.length+loss at cap
      omega
    let lift (a : {y // y∈B}) : {y // y∈A} := ⟨a.val,(List.mem_filter.mp a.property).1⟩
    let nextOK (a : {y // y∈B}) := ih (lift a) (old.2.2 (lift a)) (geo.2 (lift a)) (all.2 (lift a))
    let r := CoreRun.center x B new (Nat.lt_of_lt_of_le pos many) (nd.filter _)
      (fun a=>okay (lift a)) (fun a=>Classical.choose (nextOK a))
    exact ⟨r,⟨many,fun _ a=>old.2.1 (lift ⟨_,a⟩).property,
      fun a=>(Classical.choose_spec (nextOK a)).1⟩,
      ⟨fun _ a=>geo.1 (lift ⟨_,a⟩).property,fun a=>(Classical.choose_spec (nextOK a)).2.1⟩,
      ⟨fun _ a=>of_decide_eq_true (List.mem_filter.mp a).2,
        fun a=>(Classical.choose_spec (nextOK a)).2.2.1⟩,
      ⟨congrArg (List.filter (fun y=>decide (y∈cell x))) all.1,
        fun a=>(Classical.choose_spec (nextOK a)).2.2.2⟩⟩

end BHPT.SmallCore.ExceptionalSelected.Light
