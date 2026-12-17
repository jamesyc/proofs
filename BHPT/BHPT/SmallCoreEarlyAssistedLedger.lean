module
public import BHPT.SmallCoreOriginalPaidRehost

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable {T : Tree} {old extra : List (Fin T.order)}
    {core : List (Edge (m+1+p))}
    {f : PartialEmbedding T.graph (debitForest Z.hostGraph core) old}
    {out : PartialEmbedding T.graph (debitForest Z.hostGraph core) (old++extra)}
    {later past : DirectedSystem (m+1+p)}

/-- Store the focused core and star accounts separately, while appending
the actual native complete prefix payment to the same global EarlyRun.
The two ledgers are related by exact physical permutation. Thus an
auxiliary proof's bookkeeping cannot create a second independent
physical embedding of these guests. -/
theorem EarlyRun.add_assisted {prev : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits prev)
    (pastNL : noLoops past) (afterNL : noLoops later)
    (prevMass : (Z.internalDebits++prev).Perm (core++orientedDebit past pastNL))
    (K : Graph (m+1+p))
    (oldCoreOff : ∀ e∈f.payment (fun _ => true),e∉K.edges)
    (oldStarsHere : orientedDebit past pastNL⊆K.edges)
    (newStars : orientedDebit later afterNL⊆(debitForest K (orientedDebit past pastNL)).edges)
    (newAvailable : orientedDebit later afterNL⊆(debitForest Z.hostGraph core).edges)
    (unique : (orientedDebit later afterNL).Nodup)
    (keep : ∀ u∈old,out.image u=f.image u)
    (named : PaidOriginal f later extra out)
    (place : Z.EarlyFootprint (old++extra) out.image) :
    ∃ next,Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      (Z.internalDebits++next).Perm
        ((core++f.payment (fun _ => true))++orientedDebit (past++later) (noLoops_append pastNL afterNL)) := by
  have disj (e : Edge (m+1+p)) (h : e∈orientedDebit later afterNL) : e∉f.payment (fun _ => true) :=
    fun old => oldCoreOff e old (mem_debitForest.mp (newStars h)).1
  have rep := named.exact_payment keep afterNL unique disj
  have avail : out.payment (fun _ => true)⊆(debitForest Z.hostGraph (Z.internalDebits++prev)).edges := by
    intro e em
    rcases List.mem_append.mp (rep.mem_iff.mpr em) with current|star
    · have now := mem_debitForest.mp (f.payment_available _ current)
      refine mem_debitForest.mpr ⟨now.1,?_⟩
      intro seen
      exact (List.mem_append.mp (prevMass.mem_iff.mp seen)).elim now.2
        (fun h => oldCoreOff e current (oldStarsHere h))
    · have now := mem_debitForest.mp (newAvailable star)
      refine mem_debitForest.mpr ⟨now.1,?_⟩
      intro seen
      exact (List.mem_append.mp (prevMass.mem_iff.mp seen)).elim now.2
        (mem_debitForest.mp (newStars star)).2
  let loc := out.rehostPaid avail
  let next := prev++loc.payment (fun _ => true)
  refine ⟨next,⟨.add Z.internalDebits run _ _ loc _ place⟩,?_⟩
  have body := prevMass.append rep.symm
  let C := f.payment (fun _ => true)
  let S := orientedDebit past pastNL
  let L := orientedDebit later afterNL
  have move : ((core++S)++(C++L)).Perm ((core++C)++(S++L)) := by
    have g := ((List.perm_append_comm (l₁:=S) (l₂:=C)).append_left core).append_right L
    simpa only [List.append_assoc] using g
  unfold next
  rw [out.rehost_payment avail,orientedDebit_append pastNL afterNL,←List.append_assoc]
  exact body.trans move

end BHPT.SmallCore.Regular.Layout
