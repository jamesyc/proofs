module
public import BHPT.AtomBulkFinishInner

@[expose] public section

/-! # Both orientations on a single physical edge

The two ideal directed values need not coincide. The parity bit
used to derive them cancels only after addition. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

theorem price_symmetric (i : Fin g) (y z : Fin v) :
    B.edgePrice i z y=B.edgePrice i y z := by
  let Q := B.sparse.ground B.bank.roster B.reach
  have swap (y z) : Q.common i [y,z]→Q.common i [z,y] := by
    intro h
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,by simp⟩⟩
    · intro u m; apply h.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
      exact Or.symm m
    intro u m t
    rw [List.mem_singleton.mp m] at t
    exact (List.pairwise_cons.mp h.2).1 z (by simp) (Q.flip _ _ t)
  have sym : edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge z y =
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z := by
    by_cases e : y=z
    · rw [e]
    rw [edgeFactor_of_ne _ _ _ _ z y (Ne.symm e),edgeFactor_of_ne _ _ _ _ y z e]
    have d : y.val≠z.val := fun e' => e (Fin.ext e')
    have eq : Edge.ofDistinct z y (Ne.symm e)=Edge.ofDistinct y z e := by
      unfold Edge.ofDistinct
      split <;> split <;> first | rfl | omega
    rw [eq]
  classical
  unfold edgePrice
  rw [sym]
  by_cases h : Q.common i [y,z]
  · rw [ite_eq_left h,ite_eq_left (swap y z h),Rat.mul_comm (slotFactor _ _ _ _ i z)]
  rw [ite_eq_right h,ite_eq_right (fun t => h (swap z y t))]

def joint (E : EdgeLaw v) (y z : Fin v) := E.joint (y,z)+E.joint (z,y)

noncomputable def wanted (i : Fin g) (y z : Fin v) :=
  ((D.atGuest i).map fun a =>
    ((B.job a).inside.length:Rat)*joint (B.cell a).source y z).sum

theorem internal_wanted (i : Fin g) (y z : Fin v) :
    (B.inner i y z).goal+(B.inner i z y).goal=B.wanted i y z := by
  rw [BulkReport.goal,BulkReport.goal,←B.add,total,wanted]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_const,←(B.cell a).root.inside_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only [inner]
  by_cases h : x.val+1<(B.job a).free
  · let E := B.cell a
    obtain ⟨s,b⟩ := unitAverage_pair E.root E.trials _ (E.root.trunk_mem x h)
      (E.root.trunk_inside x h)
    rw [ite_eq_left h,Rat.one_mul,Rat.one_mul,dite_eq_left h,
      path,path,dite_eq_left h,dite_eq_left h]
    dsimp only [BulkDemand.target,BulkDemand.two]
    rw [b y z,b z y,Rat.add_comm,orient_pair_symm]
    rfl
  rw [ite_eq_right h,Rat.zero_mul,Rat.zero_mul,Rat.zero_add,dite_eq_right h]

noncomputable def edgeBill {N : Nat} (i : Fin g) (y z : Fin v) :=
  BulkReport.error B*((3*N:Nat):Rat) +
    (B.inner i y z).surcharge*(R.exceptionCost B.label B.slots B.edges i:Rat)

theorem ordinary_pair (i : Fin g) (y z : Fin v)
    (cost : D.Costed w N limit) (within : (F i).order≤N) :
    (v:Rat)^2*(B.directed i y z+B.directed i z y) ≤
      B.edgePrice i y z*(B.wanted i y z+
          ((B.inner i y z).delivered+(B.inner i z y).delivered)) +
      (B.edgeBill (N:=N) i y z+B.edgeBill (N:=N) i z y) := by
  have a := B.directed_cap i y z cost within
  have b := B.directed_cap i z y cost within
  dsimp only at a b
  rw [B.price_symmetric] at b
  rw [Rat.mul_add,←B.internal_wanted]
  unfold edgeBill
  exact (show ∀ a b c d e f g h j : Rat,
     a≤c*(d+e)+h→b≤c*(f+g)+j→a+b≤c*((d+f)+(e+g))+(h+j) by intros;grind) _ _ _ _ _ _ _ _ _ a b

end BulkBoard
end BHPT.AtomPrep.PinMerge
