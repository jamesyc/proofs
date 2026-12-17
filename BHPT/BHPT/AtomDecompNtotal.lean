module
public import BHPT.AtomDecompNbills

@[expose] public section

/-! Per-guest total site mass without multiplying by K. The proof
pays each sorted site from its actual original vertex, hence holds
uniformly for all signed lists with that envelope. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Decomp
variable {v g K w N : Nat} {F : Family g} {D : AtomDecomposition F K} {L : Fin g→Nat}

noncomputable def atGuest (D : AtomDecomposition F K) (i : Fin g) := vertices (D.here i)

namespace Expansion
variable (R : D.Expansion) (label : (i : Fin g)→Fin (F i).order→Fin v)
  (slot : Fin g→Fin v→Bool) (edge : Edge v→Bool)

theorem chamber_debit {a i} (m : a∈D.atGuest i) :
    (R.table label slot edge a).rowWeight ≤
      ((D.chamber i a).map (fun x => 1+(F i).graph.degree x)).sum := by
  have e : (D.job a).1=i := (mem_vertices (P:=D.here i)).mp m
  subst i
  rw [D.chamber_eq (A:=(D.job a).2) rfl]
  apply Nat.le_trans ((R.origin a).sorted.row_debit _ _ _ _)
  exact Nat.le_of_eq (((R.origin a).same.map _).sum_nat)

theorem total (B : D.Costed w N L) (i : Fin g) :
    ((D.atGuest i).map fun a => (R.table label slot edge a).rowWeight).sum≤
      (F i).order+2*(F i).size := by
  have m := Tariff.image_le (nd (D.here i)) (List.finRange (F i).order)
    (D.chamber i) (fun x => 1+(F i).graph.degree x)
    (fun a => (R.table label slot edge a).rowWeight)
    (fun _ _ _ _ => List.mem_finRange _) (by
      intro a h
      obtain ⟨A,e⟩ := D.within (mem_vertices.mp h)
      rw [D.chamber_eq e]
      exact A.freeDistinct)
    (fun _ m _ n _ => B.identify (mem_vertices.mp m) (mem_vertices.mp n))
    (fun _ h => R.chamber_debit label slot edge h)
  rw [Graph.sum_map_add,DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange,
      (F i).graph.degree_sum _ (List.nodup_finRange _)
      (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)] at m
  exact m

theorem total_within (B : D.Costed w N L) (i : Fin g) (within : (F i).order≤N) :
    ((D.atGuest i).map fun a => (R.table label slot edge a).rowWeight).sum≤3*N := by
  have h := R.total label slot edge B i
  have p := (F i).order_eq_size_add_one
  omega

theorem bill (B : D.Costed w N L) (i : Fin g)
    (f : ∀ a, Fin (R.table label slot edge a).free→Nat)
    (cap : ∀ a,∀ x, f a x≤(R.table label slot edge a).siteWeight x) :
    ((D.atGuest i).map fun a => ((List.finRange _).map (f a)).sum).sum≤
      (F i).order+2*(F i).size :=
  Nat.le_trans (DegreeLedger.sum_map_le _ _ _ fun a _ =>
    DegreeLedger.sum_map_le _ _ _ (fun x _ => cap a x)) (R.total label slot edge B i)

end Expansion

end BHPT.AtomPrep.AtomDecomposition
