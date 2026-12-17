module
public import BHPT.SmallCoreEarlyAssistedLedger

@[expose] public section

namespace BHPT.SmallCore.PartialEmbedding

theorem payment_on_panel {G : Graph v} {H : Graph w} {L : List (Fin v)}
    (f : PartialEmbedding G H L) (owner : Edge v→Bool) (P : List (Fin w))
    (support : ∀ u∈L,f.image u∈P) {e : Edge w} (paid : e∈f.payment owner) :
    Assisted.onPanel P e := by
  obtain ⟨original,_,rfl⟩ := List.mem_map.mp paid
  have own := mem_ownedSource.mp original.property
  have lo := support original.val.low own.2.1
  have hi := support original.val.high own.2.2.1
  rcases f.transport_ends original with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨a.symm ▸ lo,b.symm ▸ hi⟩
  · exact ⟨b.symm ▸ hi,a.symm ▸ lo⟩

end BHPT.SmallCore.PartialEmbedding

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {old extra : List (Fin T.order)}
    {core ignored : List (Edge (m+1+p))}
    {f : PartialEmbedding T.graph (debitForest Z.hostGraph core) old}
    {out : PartialEmbedding T.graph (debitForest Z.hostGraph core) (old++extra)}
    {later past : DirectedSystem (m+1+p)}

/-- Fixed earlier payments outside this stage's current palette stay on
the original host ledger, but need not be counted as if they occupied a
local donor address.  Original source and complete host payment remain
identical after extending the audit history. -/
theorem EarlyRun.add_assisted_outside {prev : List (Edge (m+1+p))}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits prev)
    (pastNL : noLoops past) (afterNL : noLoops later)
    (prevMass : (Z.internalDebits++prev).Perm (ignored++(core++orientedDebit past pastNL)))
    (K : Graph (m+1+p))
    (oldCoreOff : ∀ e∈f.payment (fun _ => true),e∉K.edges)
    (oldStarsHere : orientedDebit past pastNL⊆K.edges)
    (newStars : orientedDebit later afterNL⊆(debitForest K (orientedDebit past pastNL)).edges)
    (newAvailable : orientedDebit later afterNL⊆(debitForest Z.hostGraph core).edges)
    (unique : (orientedDebit later afterNL).Nodup)
    (keep : ∀ u∈old,out.image u=f.image u)
    (named : PaidOriginal f later extra out)
    (place : Z.EarlyFootprint (old++extra) out.image)
    (ignoredOff : ∀ e∈out.payment (fun _ => true),e∉ignored) :
    ∃ next,Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      (Z.internalDebits++next).Perm
        (ignored++((core++f.payment (fun _ => true))++orientedDebit (past++later) (noLoops_append pastNL afterNL))) := by
  have disj (e : Edge (m+1+p)) (h : e∈orientedDebit later afterNL) : e∉f.payment (fun _ => true) :=
    fun old => oldCoreOff e old (mem_debitForest.mp (newStars h)).1
  have rep := named.exact_payment keep afterNL unique disj
  have avail : out.payment (fun _ => true)⊆(debitForest Z.hostGraph (Z.internalDebits++prev)).edges := by
    intro e em
    have miss : e∉ignored := ignoredOff e em
    rcases List.mem_append.mp (rep.mem_iff.mpr em) with current|star
    · have now := mem_debitForest.mp (f.payment_available _ current)
      refine mem_debitForest.mpr ⟨now.1,?_⟩
      intro seen
      have inc := (List.mem_append.mp (prevMass.mem_iff.mp seen)).resolve_left miss
      exact (List.mem_append.mp inc).elim now.2 (fun h => oldCoreOff e current (oldStarsHere h))
    · have now := mem_debitForest.mp (newAvailable star)
      refine mem_debitForest.mpr ⟨now.1,?_⟩
      intro seen
      have inc := (List.mem_append.mp (prevMass.mem_iff.mp seen)).resolve_left miss
      exact (List.mem_append.mp inc).elim now.2 (mem_debitForest.mp (newStars star)).2
  let loc := out.rehostPaid avail
  let next := prev++loc.payment (fun _ => true)
  refine ⟨next,⟨.add Z.internalDebits run _ _ loc _ place⟩,?_⟩
  have body := prevMass.append rep.symm
  let C := f.payment (fun _ => true)
  let S := orientedDebit past pastNL
  let L := orientedDebit later afterNL
  have move : ((ignored++(core++S))++(C++L)).Perm (ignored++((core++C)++(S++L))) := by
    have give := (((List.perm_append_comm (l₁:=S) (l₂:=C)).append_left core).append_right L).append_left ignored
    simpa only [List.append_assoc] using give
  unfold next
  rw [out.rehost_payment avail,orientedDebit_append pastNL afterNL,←List.append_assoc]
  exact body.trans move

end BHPT.SmallCore.Regular.Layout
