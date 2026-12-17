module
public import BHPT.PathCasePiece

@[expose] public section

/-! Real matched and repaired endpoint-constrained runs, indexed by the
original D or E job. Edges are distinct globally and every new slot is
distinct within its original guest. -/

namespace BHPT.PathCase
open BHPT.AtomPrep

variable {v g j : Nat} {G : Graph v}

structure PieceRoster (G : Graph v) (g j : Nat) where
  free : Fin j → Nat
  job : (i : Fin j) → Piece G g (free i)

namespace PieceRoster
variable (D : PieceRoster G g j)

abbrev templates (i : Fin j) : AtomTemplate v g := (D.job i).template

def positionLegal (f : AtomChoice D.templates) : Prop :=
  (D.job f.1).positionLegal f.2

noncomputable def paidRun (P : PaidOrdinaryAtoms D.templates) (i : Fin j) :
    Run G (D.free i+1) := (D.job i).run (P.pick i)

@[simp] theorem paid_start (P : PaidOrdinaryAtoms D.templates) (i : Fin j) :
    (D.paidRun P i).site 0=(D.job i).start := Piece.run_start .. 

@[simp] theorem paid_stop (P : PaidOrdinaryAtoms D.templates) (i : Fin j) :
    (D.paidRun P i).site (Fin.last (D.free i+1))=(D.job i).stop := Piece.run_finish ..

theorem actualEdges (P : PaidOrdinaryAtoms D.templates) (i : Fin j) :
    (D.paidRun P i).edges = (P.pick i).edges := Piece.run_edges ..

theorem actualEdge_disjoint (P : PaidOrdinaryAtoms D.templates)
    {i k : Fin j} (ne : i≠k) {e : Edge v}
    (a : e∈(D.paidRun P i).edges) (b : e∈(D.paidRun P k).edges) : False := by
  rw [D.actualEdges] at a b
  let R : AtomChoice D.templates := ⟨i,P.pick i⟩
  let Q : AtomChoice D.templates := ⟨k,P.pick k⟩
  have p := FStock.PaidRuns.unique_owner P.edgesDistinct (P.pick_mem i) (P.pick_mem k)
    (show e∈R.edges from a) (show e∈Q.edges from b)
  exact ne (congrArg Sigma.fst p)

theorem actualSlot_mem (P : PaidOrdinaryAtoms D.templates)
    (i : Fin j) {x : Fin v} (h : (D.paidRun P i).interior x) :
    ((D.job i).guest,x)∈AtomChoice.slots (⟨i,P.pick i⟩ : AtomChoice D.templates) := by
  have a := (D.job i).interior_room (P.pick i) h
  exact List.mem_map.mpr ⟨x,a,rfl⟩

theorem actualSlot_disjoint (P : PaidOrdinaryAtoms D.templates)
    {i k : Fin j} (ne : i≠k) (same : (D.job i).guest=(D.job k).guest) {x : Fin v}
    (a : (D.paidRun P i).interior x) (b : (D.paidRun P k).interior x) : False := by
  have u := D.actualSlot_mem P i a
  have w := D.actualSlot_mem P k b
  rw [same] at u
  have z := FStock.PaidRuns.unique_owner P.slotsDistinct (P.pick_mem i) (P.pick_mem k) u w
  exact ne (congrArg Sigma.fst z)

theorem interior_pos_index (P : PaidOrdinaryAtoms D.templates)
    (i : Fin j) (t : Fin (D.free i)) :
    (D.paidRun P i).site ⟨t.val+1,by have h := t.isLt; omega⟩ = (P.pick i).atFree t := by
  change (P.pick i).embedding.toFun (lineLabel _ _) =
    (P.pick i).embedding.toFun (Fin.castAdd 2 t)
  apply congrArg (P.pick i).embedding.toFun
  apply Fin.ext
  have nz : t.val+1 ≠ 0 := by omega
  have nt : t.val+1 ≠ D.free i+1 := by have h := t.isLt; omega
  rw [lineLabel,dite_eq_right nz,dite_eq_right nt]
  rfl

theorem preserves_position (P : PaidOrdinaryAtoms D.templates)
    (good : ∀ a∈P.choices,D.positionLegal a)
    (i : Fin j) (t : Fin (D.free i)) :
    (D.job i).position t ((D.paidRun P i).site ⟨t.val+1,by have h := t.isLt; omega⟩)=true := by
  rw [D.interior_pos_index]
  exact good _ (P.pick_mem i) t

theorem preserves_mask (P : PaidOrdinaryAtoms D.templates)
    (i : Fin j) (x : Fin v) (h : (D.paidRun P i).interior x) : (D.job i).free x=true := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ((D.job i).interior_room (P.pick i) h)
  exact (P.pick i).slotsAllowed t

end PieceRoster
end BHPT.PathCase
