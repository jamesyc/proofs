module
public import BHPT.AtomDecompAScharge

@[expose] public section

/-! No new parent image is sampled in the terminal interface:
read the unique placed parent from the paid ordinary layout. -/
namespace BHPT.AtomPrep.AtomDecomposition.Installed
open Binary Coins Nibble TerminalMoments PinMerge Decomp
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (I : D.Installed v)
    (W : PaidOrdinaryAtoms I.templates)

theorem pending_eq (i : Fin g) : D.pending i =
    (List.finRange (F i).order).filter (fun x => !(I.layout.frame W i).active x) := by
  apply congrArg (fun p => (List.finRange (F i).order).filter p)
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Bool.not_eq_true']
  exact I.terminal.symm.trans AtomVertexPhase.inactive.symm

def query (P : Leaf.Frames F v) (s : Site F) := Leaf.request P s.1 s.2

theorem query_distinct (P : Leaf.Frames F v) (same : ∀ i,
    ∀ x∈(D i).terminal,(P i).active x=false)
    {s t : Site F} (b : s∈D.idList) (c : t∈D.idList) (d : query P s=query P t) : s=t := by
  obtain ⟨i,x⟩ := s
  obtain ⟨j,y⟩ := t
  have a : i=j := congrArg Prod.snd d
  subst j
  have h := same i x (D.idList_mem.mp b)
  have k := same i y (D.idList_mem.mp c)
  have e : (P i).pin ((P i).parent x)=(P i).pin ((P i).parent y) := congrArg Prod.fst d
  exact congrArg (Sigma.mk i) ((P i).parentInj h k
    ((P i).pinInj ((P i).parentActive x h) ((P i).parentActive y k) e))

noncomputable def ledger : TerminalRoster D.idList.length v g where
  image u := I.layout.placed W (D.treeOf u) (D.parentOf u)
  guest := D.treeOf
  no_repeat := by
    intro a b eq same
    exact get_inj D.idList_distinct
      (query_distinct (D:=D) (I.layout.frame W)
        (fun _ _ m => AtomVertexPhase.inactive.mpr (I.terminal.mpr m))
        (List.get_mem _ _) (List.get_mem _ _) (Prod.ext eq same))

theorem queue : (I.ledger W).queue=Leaf.requests (I.layout.frame W) := by
  change (List.finRange D.idList.length).map
    (fun u => query (I.layout.frame W) (D.leafAt u))=_
  rw [D.idList_axis,idList,List.map_flatMap,Leaf.requests]
  apply congrArg (fun f => (List.finRange g).flatMap f)
  funext i
  rw [I.pending_eq W,List.map_map]
  rfl

end BHPT.AtomPrep.AtomDecomposition.Installed
