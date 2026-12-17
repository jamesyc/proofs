module
public import BHPT.SmallCoreRegularPrimaryReceipt
public import BHPT.SmallCoreRegularAssembly
public import BHPT.SmallCoreAssistedClosedCharge

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

private theorem mass_flat (L : List (List α)) (f : α→Nat) :
    mass L.flatten f=mass L (fun row => mass row f) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,mass_append_exact,ih]
    rfl

private theorem indexed_mass (L : List α) (f : α→Nat) :
    Series (fun i : Fin L.length => f (L.get i))=mass L f := by
  change (List.ofFn (f ∘ L.get)).sum=(L.map f).sum
  rw [←List.map_ofFn]
  have h : List.ofFn L.get=L := List.ofFn_getElem
  rw [h]

private theorem indexed_mass_cast (L : List α) (f : α→Nat) (len : L.length=k) :
    Series (fun i : Fin k => f (L.get (Fin.cast len.symm i)))=mass L f := by
  subst k
  exact indexed_mass L f

private theorem fin_range_mass (f : Fin k→Nat) : mass (List.finRange k) f=Series f := by
  simp [mass,Series,List.finRange,List.map_ofFn,Function.comp_def]

theorem regular_exact_mass :
    Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
      mass Z.chosen.regular.flatten (Regular.sizes G) := by
  rw [mass_flat,←indexed_mass]
  apply congrArg Series
  funext i
  exact indexed_mass_cast (Z.regBlock i) (Regular.sizes G) (Z.regRow i).len

theorem far_original_inventory {η : Rat} (A : Far F D n m R δ β η p) :
    mass A.plan.activeFringe (Regular.sizes A.joined.family)+
      Series (fun i => totalEdges (BlockClass.originalBlock A.joined.family
        (A.plan.regBlock i) (A.plan.regRow i).len))=totalEdges F := by
  rw [A.plan.regular_exact_mass,←mass_append_exact,←A.joined.total]
  exact ((A.plan.regular_split.map (Regular.sizes A.joined.family)).sum_nat).trans
    (fin_range_mass (Regular.sizes A.joined.family))

theorem near_original_inventory {κ : Nat} (A : Near F D n m R κ δ β p) :
    mass (A.plan.activeFringe.map A.origins.first++A.origins.extras) (Regular.sizes F)+
      Series (fun i => totalEdges (BlockClass.originalBlock (primary F A.origins)
        (A.plan.regBlock i) (A.plan.regRow i).len))=totalEdges F := by
  let U := A.plan.activeFringe.map A.origins.first
  let V := A.plan.chosen.regular.flatten.map A.origins.first
  let L := A.origins.extras
  have perm : (U++V++L).Perm (List.finRange g) := by
    have h := (A.plan.regular_split.map A.origins.first).append_right L
    rw [List.map_append] at h
    exact h.trans A.origins.first_extra_perm
  have h := (perm.map (Regular.sizes F)).sum_nat
  have h' : mass (U++V++L) (Regular.sizes F)=totalEdges F := h.trans (fin_range_mass (Regular.sizes F))
  rw [mass_append_exact,mass_append_exact] at h'
  rw [A.plan.regular_exact_mass,mass_append_exact]
  have eq : mass V (Regular.sizes F)=mass A.plan.chosen.regular.flatten (Regular.sizes (primary F A.origins)) := by
    unfold V mass
    rw [List.map_map]
    rfl
  change mass U (Regular.sizes F)+mass L (Regular.sizes F)+_ = _
  rw [←eq]
  omega

theorem complete_odd_count (n : Nat) : (Edge.complete (2*n+1)).length=(2*n+1)*n := by
  rw [Edge.length_complete]
  have h := Edge.twice_capacity (2*n+1)
  rw [show (2*n+1)-1=2*n by omega,Nat.mul_left_comm (2*n+1) 2] at h
  have t : (2*n+1)*n=n*(2*n+1) := Nat.mul_comm _ _
  omega

end BHPT.SmallCore.Regular.Layout
