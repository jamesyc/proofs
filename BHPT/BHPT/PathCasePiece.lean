module
public import BHPT.PathCaseRunCompose
public import BHPT.AtomBulkFinishSites
public import BHPT.PathCaseOuterRejoin

@[expose] public section

/-! A path piece is a genuine native matching atom: its two fixed
anchors contribute no guest-slot tokens; every new interior and edge
has its own exact token. Position-specific restrictions are imposed
when listing the admissible realizations, not by duplicating resources. -/

namespace BHPT.PathCase
open BHPT.AtomPrep

variable {v g u : Nat}

structure Piece (G : Graph v) (g u : Nat) where
  guest : Fin g
  start : Fin v
  stop : Fin v
  apart : start≠stop
  free : Fin v→Bool
  position : Fin u→Fin v→Bool

def lineLabel (u : Nat) (i : Fin (u+2)) : Fin (u+2) :=
  if h : i.val=0 then ⟨u,by omega⟩
  else if k : i.val=u+1 then ⟨u+1,by omega⟩
  else ⟨i.val-1,by have x := i.isLt; omega⟩

theorem lineLabel_inj (u : Nat) {i k : Fin (u+2)} (e : lineLabel u i = lineLabel u k) : i=k := by
  apply Fin.ext
  have ii := i.isLt
  have kk := k.isLt
  have r := congrArg Fin.val e
  by_cases a : i.val=0 <;> by_cases b : i.val=u+1 <;>
    by_cases c : k.val=0 <;> by_cases d : k.val=u+1 <;>
    simp [lineLabel,a,b,c,d] at r <;> omega

def lineEdge (u : Nat) (i : Fin (u+1)) : Edge (u+2) :=
  Edge.ofDistinct (lineLabel u i.castSucc) (lineLabel u i.succ) (fun h =>
    by have q := congrArg Fin.val (lineLabel_inj u h); change i.val=i.val+1 at q; omega)

private theorem line_before (u : Nat) (i : Fin (u+1)) :
    lineLabel u i.castSucc ≠ lineLabel u i.succ := by
  intro e
  have q := congrArg Fin.val (lineLabel_inj u e)
  change i.val=i.val+1 at q
  omega

private theorem lineEdge_ends (u : Nat) (i : Fin (u+1)) :
    ((lineEdge u i).low = lineLabel u i.castSucc ∧ (lineEdge u i).high = lineLabel u i.succ) ∨
    ((lineEdge u i).low = lineLabel u i.succ ∧ (lineEdge u i).high = lineLabel u i.castSucc) := by
  unfold lineEdge Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

theorem lineEdge_inj (u : Nat) {i j : Fin (u+1)} (e : lineEdge u i = lineEdge u j) : i=j := by
  have p := lineEdge_ends u i
  rw [e] at p
  have q := lineEdge_ends u j
  rcases p with p|p <;> rcases q with q|q
  · exact Fin.ext (congrArg (fun a : Fin (u+2) => a.val) (lineLabel_inj u (p.1.symm.trans q.1)))
  · have r := congrArg Fin.val (lineLabel_inj u (p.1.symm.trans q.1))
    have s := congrArg Fin.val (lineLabel_inj u (p.2.symm.trans q.2))
    change i.val=j.val+1 at r
    change i.val+1=j.val at s
    omega
  · have r := congrArg Fin.val (lineLabel_inj u (p.1.symm.trans q.1))
    have s := congrArg Fin.val (lineLabel_inj u (p.2.symm.trans q.2))
    change i.val+1=j.val at r
    change i.val=j.val+1 at s
    omega
  · exact Fin.ext (congrArg (fun a : Fin (u+2) => a.val) (lineLabel_inj u (p.2.symm.trans q.2)))

def lineGraph (u : Nat) : Graph (u+2) :=
  ⟨(List.finRange (u+1)).map (lineEdge u),
    List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun h e => h (lineEdge_inj u e)))⟩

namespace Piece
variable {G : Graph v} (C : Piece G g u)

abbrev template : AtomTemplate v g where
  guest := C.guest
  free := u
  fixed := 2
  graph := lineGraph u
  edgeBound := by simp [lineGraph]
  anchor i := if i.val=0 then C.start else C.stop
  slotOK := C.free
  edgeOK := fun e => decide (e∈G.edges)

theorem line_emb_edge (E : Edge.Embedding (u+2) v) (i : Fin (u+1)) :
    Edge.map E (lineEdge u i) =
      Edge.ofDistinct (E.toFun (lineLabel u i.castSucc)) (E.toFun (lineLabel u i.succ))
        (fun e => line_before u i (E.injective e)) := by
  unfold Edge.map
  have e (x y : Fin (u+2)) (p : x≠y)
      (aa : (lineEdge u i).low = x) (bb : (lineEdge u i).high = y) :
      Edge.ofDistinct (E.toFun (lineEdge u i).low) (E.toFun (lineEdge u i).high)
        (fun e => (lineEdge u i).low_ne_high (E.injective e)) =
      Edge.ofDistinct (E.toFun x) (E.toFun y) (fun q => p (E.injective q)) := by
    subst x
    subst y
    rfl
  rcases lineEdge_ends u i with p|p
  · exact e _ _ (line_before u i) p.1 p.2
  · exact (e _ _ (line_before u i).symm p.1 p.2).trans (Run.edge_ofDistinct_comm _)

def run (R : AtomRealization C.template) : Run G (u+1) where
  site i := R.embedding.toFun (lineLabel u i)
  inj h := lineLabel_inj u (R.embedding.injective h)
  walk i := by
    have x := R.edgesAllowed (lineEdge u i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    have ex : Edge.map R.embedding (lineEdge u i) ∈ G.edges := of_decide_eq_true x
    have defn := line_emb_edge (u := u) R.embedding i
    rw [defn] at ex
    refine ⟨_,ex,?_⟩
    unfold Edge.ofDistinct
    split <;> simp [Edge.low,Edge.high]

@[simp] theorem run_start (R : AtomRealization C.template) : (C.run R).site 0=C.start := by
  change R.embedding.toFun (lineLabel u 0)=C.start
  have eq : lineLabel u 0 = Fin.natAdd u (0:Fin 2) := by apply Fin.ext; simp [lineLabel]
  rw [eq]
  exact R.attends (0:Fin 2)

@[simp] theorem run_finish (R : AtomRealization C.template) : (C.run R).site (Fin.last (u+1))=C.stop := by
  change R.embedding.toFun (lineLabel u (Fin.last (u+1)))=C.stop
  have eq : lineLabel u (Fin.last (u+1)) = Fin.natAdd u (1:Fin 2) := by
    apply Fin.ext
    simp [lineLabel]
  rw [eq]
  exact R.attends (1:Fin 2)

theorem run_edges (R : AtomRealization C.template) : (C.run R).edges = R.edges := by
  unfold Run.edges AtomRealization.edges
  change ((List.finRange (u+1)).map (C.run R).edge) =
    (((List.finRange (u+1)).map (lineEdge u)).map (Edge.map R.embedding))
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact (line_emb_edge R.embedding a).symm

theorem interior_room (R : AtomRealization C.template) {x : Fin v} (h : (C.run R).interior x) :
    x∈R.slots := by
  obtain ⟨i,i0,i1,rfl⟩ := h
  let a : Fin u := ⟨i.val-1,by omega⟩
  refine List.mem_map.mpr ⟨a,List.mem_finRange a,?_⟩
  apply congrArg R.embedding.toFun
  apply Fin.ext
  have iN : i.val≠u+1 := by omega
  rw [lineLabel,dite_eq_right (Nat.ne_of_gt i0),dite_eq_right iN]
  rfl

def positionLegal (R : AtomRealization C.template) : Prop :=
  ∀ i : Fin u,C.position i (R.embedding.toFun (Fin.castAdd 2 i))=true

end Piece
end BHPT.PathCase
