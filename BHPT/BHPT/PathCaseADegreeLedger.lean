module
public import BHPT.PathCaseAShieldedReceipt
public import BHPT.AtomDecompPayment
public import BHPT.TerminalDegreeSpend

@[expose] public section

/-! The P-cropped exterior uses the actual prior and ordinary expense.
The residual upper is the complement of measured spent incidences,
not a property transferred from the S ledger. -/
namespace BHPT.AtomPrep.AtomDecomposition.Trim
open BHPT.SmallCore BHPT.PathCase BHPT.Coins BHPT.Nibble BHPT.AtomPrep.PinMerge
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    (C : D.Trim) (I : D.Installed v) (P : PaidOrdinaryAtoms (C.templates I))

theorem physical_degree_account (x : Fin v) :
    (C.residual I P).degree x +
      edgeIncidence x (I.receipts.map AtomPriorReceipt.paid) +
      edgeIncidence x (P.choices.flatMap AtomChoice.edges) = v-1 := by
  let held := I.receipts.map AtomPriorReceipt.paid
  let ordinary := P.choices.flatMap AtomChoice.edges
  have disjoint : ∀ e∈held,∀ f∈ordinary,e≠f := by
    intro e he f hf ef
    subst f
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    have no := I.reserved t.val (D.mem_prior.mp t.property) _ (I.receipt_exact t)
    obtain ⟨⟨a,A⟩,ha,k⟩ := List.mem_flatMap.mp hf
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp k
    have ok : I.edgeOK _=true := A.edgesAllowed z hz
    rw [eq] at ok
    exact Bool.false_ne_true (no.symm.trans ok)
  have nd : (held++ordinary).Nodup := List.nodup_append.mpr
    ⟨I.paid_distinct,P.edgesDistinct,disjoint⟩
  have eq : (C.residual I P).edges=Hall.without (Edge.complete v) (held++ordinary) := by
    unfold residual Hall.without
    simp [held,ordinary,List.mem_append,not_or]
  have h := edgeIncidence_perm x (Hall.perm_without (Edge.complete_nodup v) nd
    (show held++ordinary⊆Edge.complete v from fun _ _ => Edge.mem_complete _))
  rw [←eq,edgeIncidence_append,edgeIncidence_append] at h
  have full := TerminalMoments.complete_degree_literal x
  change edgeIncidence x (Edge.complete v)=v-1 at full
  change _ + edgeIncidence x (C.residual I P).edges=_ at h
  change edgeIncidence x (C.residual I P).edges+edgeIncidence x held+edgeIncidence x ordinary=v-1
  change edgeIncidence x held+edgeIncidence x ordinary+edgeIncidence x (C.residual I P).edges=_ at h
  rw [full] at h
  omega

theorem residual_upper_from_paid_degree (Q : Graph v) (x : Fin v) (q : Nat)
    (priorBulk raw degreeError rawError : Rat)
    (paid : priorBulk-degreeError≤
      ((edgeIncidence x (I.receipts.map AtomPriorReceipt.paid)+
        edgeIncidence x (P.choices.flatMap AtomChoice.edges):Nat):Rat))
    (rawDegree : raw-rawError≤(Q.degree x:Rat))
    (total : ((v-1:Nat):Rat)≤priorBulk+raw)
    (fits : degreeError+rawError≤(q:Rat)) :
    (C.residual I P).degree x≤Q.degree x+q := by
  have eq := congrArg (fun a : Nat => (a:Rat)) (C.physical_degree_account I P x)
  simp only [Rat.natCast_add] at eq paid
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_add]
  grind

end BHPT.AtomPrep.AtomDecomposition.Trim
