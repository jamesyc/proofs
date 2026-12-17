module
public import BHPT.PathCaseP2CanonicalSpurs
public import BHPT.AtomDecompMorder
public import BHPT.AtomBulkFinishIncSplit

@[expose] public section

/-! The canonical P2 mark is locally degree one on the exact rooted
template, not just adjacent to *one known* ordinary parent. -/
namespace BHPT.AtomPrep.Parity.Program
open BHPT.SmallCore Decomp PathCase Coins Nibble PinMerge
variable {g K w l v c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
    (B : BulkBoard R v c)

theorem canonical_spur_degree_one (a : Fin (S.trim C high ok).body.jobs.length)
    (x : Fin (B.job a).free) (mark : B.tagged (S.pathChanges C high ok clean B) a x=true) :
    localDegree (B.job a) x=1 := by
  let O := R.origin a
  rw [S.pathChanges_canonical C high ok clean B] at mark
  have e := O.mark_end (fun t => S.flagged C high ok ⟨a,t⟩) (clean a)
    (S.nonport C high ok a) (S.leaf_cell C high ok a) mark
  obtain ⟨lt,_,single⟩ := e
  obtain ⟨parent,adj,_,par⟩ := O.upward x.val lt
  let G := (B.job a).graph
  let vtx := Fin.castAdd (B.job a).fixed x
  let E := G.edges.filter (fun e => decide (vtx=e.low ∨ vtx=e.high))
  have nd : E.Nodup := G.nodup.filter _
  have mem (e : Edge _) (em : e∈E) : e.low.val=x.val ∧ e.high.val=O.parent x.val := by
    obtain ⟨hm,inc⟩ := List.mem_filter.mp em
    have i := of_decide_eq_true inc
    have hw : e.low.val=x.val ∨ e.high.val=x.val :=
      i.imp (fun h => (congrArg Fin.val h).symm) (fun h => (congrArg Fin.val h).symm)
    exact ⟨(single e hm hw).1,(single e hm hw).2.1⟩
  have a' : G.Adj vtx (Fin.castAdd (B.job a).fixed parent) := O.sorted.template_internal adj
  obtain ⟨f,fm,fs⟩ := a'
  have hf : f∈E := List.mem_filter.mpr ⟨fm,decide_eq_true (fs.elim
    (fun h => .inl h.1) (fun h => .inr h.1))⟩
  have sub : E⊆[f] := by
    intro e he
    apply List.mem_singleton.mpr
    have ex := mem e he
    have fx := mem f hf
    exact Subtype.ext (Prod.ext (Fin.ext (ex.1.trans fx.1.symm))
      (Fin.ext (ex.2.trans fx.2.symm)))
  have one := nd.length_le_of_subset sub
  have low : [f]⊆E := fun e he => List.mem_singleton.mp he ▸ hf
  have low' := List.Nodup.length_le_of_subset (show ([f] : List (Edge _)).Nodup by simp) low
  change E.length=1
  simp only [List.length_cons,List.length_nil,Nat.zero_add] at one low'
  omega

end BHPT.AtomPrep.Parity.Program
