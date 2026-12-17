module
public import BHPT.AtomDecompLorient

@[expose] public section

/-! The chronological primary is derived directly from an
originally spanned anchor pair. Cropping can lose a boundary, never
create an unrecorded one. -/
namespace BHPT.AtomPrep.OriginalAtom
open Decomp
variable {T : Tree} {K : Nat} (A : OriginalAtom T K) (D : AnchorTopology T K)

def Saved : Prop :=
  ∀ p∈A.fixed,∀ q∈A.fixed,p≠q→D.Spanned p q

def First (i : Fin A.fixed.length) : Prop :=
  ∀ q : Fin A.fixed.length,q≠i →
    A.fixed.get q ∈ D.newOrder ∧ A.fixed.get i∈D.bridge (A.fixed.get q)

theorem first_contact (valid : D.Sound) (recorded : A.Saved D) (pos : 0<A.fixed.length) :
    ∃ i, A.First D i := by
  let z : Fin A.fixed.length := ⟨0,pos⟩
  have k := A.boundary
  by_cases v : 1<A.fixed.length
  · let o : Fin A.fixed.length := ⟨1,v⟩
    have ne : A.fixed.get z≠A.fixed.get o := fun e => Nat.zero_ne_one
      (congrArg Fin.val (get_inj A.fixedDistinct e))
    rcases AnchorTopology.bridge_side valid (recorded (A.fixed.get z)
      (List.get_mem _ _) _ (List.get_mem _ o) ne) with h|h
    · refine ⟨o,?_⟩
      intro q neq
      have p : q.val≠1 := fun eq => neq (Fin.ext eq)
      have t := q.isLt
      have e : q=z := Fin.ext (show q.val=0 by omega)
      exact e.symm ▸ h
    · refine ⟨z,?_⟩
      intro q neq
      have p : q.val≠0 := fun eq => neq (Fin.ext eq)
      have t := q.isLt
      have e : q=o := Fin.ext (show q.val=1 by omega)
      exact e.symm ▸ h
  · refine ⟨z,?_⟩
    intro q ne
    have t := q.isLt
    exact False.elim (ne (Fin.ext (show q.val=0 by omega)))

structure Start (A : OriginalAtom T K) (D : AnchorTopology T K)
    (bad : Fin A.free.length→Bool) extends A.Origin where
  safe : bad (A.number name)=false
  first : ∀ h : primary<A.fixed.length, A.First D ⟨primary,h⟩

theorem start_exists (valid : D.Sound) (recorded : A.Saved D)
    (bad : Fin A.free.length→Bool)
    (port : ∀ p,bad (A.child p)=false) (any : ∃ x,bad x=false) :
    Nonempty (A.Start D bad) := by
  by_cases pos : 0<A.fixed.length
  · obtain ⟨i,wi⟩ := A.first_contact D valid recorded pos
    exact ⟨⟨⟨A.free.get (A.child i),A.free.get_mem _,i.val,fun _ => i.isLt,fun _ => rfl⟩,
      by rw [A.number_get]; exact port i,fun _ => wi⟩⟩
  · obtain ⟨x,u⟩ := any
    exact ⟨⟨⟨A.free.get x,A.free.get_mem _,0,fun h => False.elim (pos h),
      fun h => False.elim (pos h)⟩,by rw [A.number_get,u],fun h => False.elim (pos h)⟩⟩

theorem saved_of_subset {B : OriginalAtom T K} (b : B∈D.atoms)
    (h : A.fixed⊆B.fixed) : A.Saved D :=
  fun _ p _ q ne => ⟨ne,B,b,h p,h q⟩

end BHPT.AtomPrep.OriginalAtom
