module
public import BHPT.PathCaseCNativeStep

@[expose] public section

/-! The owned fixed edges of a C path are literal graph addresses.
They may be kept reserved across earlier paths and are spent exactly
as part of this same run, with no second debit. -/

namespace BHPT.PathCase.CPrecharge

variable {v k : Nat}

structure FixedMenu (v k : Nat) where
  names : Fin (k+1)→Fin v
  fixed : List (Fin (k+1))
  distinct : fixed.Nodup
  injective : ∀ {i j},i∈fixed→j∈fixed→names i=names j→i=j

namespace FixedMenu
variable (M : FixedMenu v k)

def fixedEdges : List (Fin k) :=
  (List.finRange k).filter fun i => decide (i.castSucc∈M.fixed ∧ i.succ∈M.fixed)

theorem fixedEdges_mem (i : Fin k) :
    i∈M.fixedEdges ↔ i.castSucc∈M.fixed ∧ i.succ∈M.fixed := by simp [fixedEdges]

def edgeName (i : {i // i∈M.fixedEdges}) : Edge v :=
  Edge.ofDistinct (M.names i.val.castSucc) (M.names i.val.succ) (fun h => by
    have p := (M.fixedEdges_mem i.val).mp i.property
    have e := M.injective p.1 p.2 h
    have z := congrArg Fin.val e
    change i.val.val=i.val.val+1 at z
    omega)

def heldEdges : List (Edge v) := M.fixedEdges.attach.map M.edgeName

theorem edge_at {G : Graph v} (R : Run G k)
    (h : ∀ i∈M.fixed,R.site i=M.names i) (i : {i // i∈M.fixedEdges}) :
    R.edge i.val=M.edgeName i := by
  have p := (M.fixedEdges_mem i.val).mp i.property
  have a := h _ p.1
  have b := h _ p.2
  apply Subtype.ext
  unfold Run.edge edgeName Edge.ofDistinct
  simp only [a,b]

theorem spent {G : Graph v} (R : Run G k) (h : ∀ i∈M.fixed,R.site i=M.names i) :
    M.heldEdges⊆R.edges := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact List.mem_map.mpr ⟨i.val,List.mem_finRange _,M.edge_at R h i⟩

def embedFixed (G : Graph v) (live : M.heldEdges⊆G.edges) :
    BHPT.SmallCore.PartialEmbedding (PathMenu.line k) G M.fixed where
  image := M.names
  injectiveOn := M.injective
  adjacent := by
    intro i j hi hj h
    obtain ⟨a,e|e⟩ := PathMenu.line_witness h
    · obtain ⟨rfl,rfl⟩ := e
      let p : {i // i∈M.fixedEdges} := ⟨a,(M.fixedEdges_mem a).mpr ⟨hi,hj⟩⟩
      refine ⟨M.edgeName p,live (List.mem_map.mpr ⟨p,List.mem_attach _ _,rfl⟩),?_⟩
      unfold edgeName Edge.ofDistinct
      split <;> simp [Edge.low,Edge.high,p]
    · obtain ⟨rfl,rfl⟩ := e
      let p : {i // i∈M.fixedEdges} := ⟨a,(M.fixedEdges_mem a).mpr ⟨hj,hi⟩⟩
      refine ⟨M.edgeName p,live (List.mem_map.mpr ⟨p,List.mem_attach _ _,rfl⟩),?_⟩
      unfold edgeName Edge.ofDistinct
      split <;> simp [Edge.low,Edge.high,p]

theorem held_live (G : Graph v) (paid reserve : List (Edge v))
    (hG : M.heldEdges⊆G.edges) (h : ∀ e∈M.heldEdges,e∉paid++reserve) :
    M.heldEdges⊆(GraphRemainder G (paid++reserve)).edges :=
  fun _ he => BHPT.SmallCore.Hall.mem_without.mpr ⟨hG he,h _ he⟩

end FixedMenu
end BHPT.PathCase.CPrecharge
