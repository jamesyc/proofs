module
public import BHPT.SmallCoreRelabel

@[expose] public section

/-! Two original Fin label sets with exactly the marked vertices
identified. Every resulting label lies in at least one of the two
original images. -/
namespace BHPT.SmallCore

def skipLabel (root x : Fin w) : Nat :=
  if x.val < root.val then x.val else x.val-1

theorem skipLabel_lt (root x : Fin w) (ne : x≠root) : skipLabel root x < w-1 := by
  have xlt := x.isLt
  have rlt := root.isLt
  have nv : x.val ≠ root.val := fun eq => ne (Fin.ext eq)
  unfold skipLabel
  split <;> omega

theorem skipLabel_injective (root : Fin w) {x y : Fin w} (xne : x≠root) (yne : y≠root)
    (eq : skipLabel root x=skipLabel root y) : x=y := by
  have nx : x.val ≠ root.val := fun eq => xne (Fin.ext eq)
  have ny : y.val ≠ root.val := fun eq => yne (Fin.ext eq)
  apply Fin.ext
  unfold skipLabel at eq
  split at eq <;> split at eq <;> omega

def restoreLabel (root : Fin w) (i : Fin (w-1)) : Fin w :=
  ⟨if i.val<root.val then i.val else i.val+1, by
    have hi := i.isLt
    split <;> omega⟩

theorem restoreLabel_ne (root : Fin w) (i : Fin (w-1)) : restoreLabel root i ≠ root := by
  intro eq
  have h := congrArg Fin.val eq
  unfold restoreLabel at h
  simp only at h
  split at h <;> omega

theorem skip_restored (root : Fin w) (i : Fin (w-1)) :
    skipLabel root (restoreLabel root i) = i.val := by
  unfold skipLabel restoreLabel
  dsimp only
  split <;> (try split) <;> omega

def wedgeLeft (v w : Nat) : Edge.Embedding v (v+(w-1)) :=
  ⟨Fin.castLE (Nat.le_add_right ..),fun eq => Fin.ext (congrArg (fun z : Fin (v+(w-1)) => z.val) eq)⟩

def wedgeRight (a : Fin v) (b : Fin w) : Edge.Embedding w (v+(w-1)) := by
  let f (x : Fin w) : Fin (v+(w-1)) :=
    if h : x=b then (wedgeLeft v w).toFun a
    else ⟨v+skipLabel b x,Nat.add_lt_add_left (skipLabel_lt b x h) v⟩
  refine ⟨f,?_⟩
  intro x y eq
  have h := congrArg Fin.val eq
  by_cases hx : x=b <;> by_cases hy : y=b
  · exact hx.trans hy.symm
  · have atA : a.val<v := a.isLt
    change (f x).val=(f y).val at h
    dsimp only [f] at h
    rw [dite_eq_left hx,dite_eq_right hy] at h
    change a.val=v+skipLabel b y at h
    omega
  · have atA : a.val<v := a.isLt
    change (f x).val=(f y).val at h
    dsimp only [f] at h
    rw [dite_eq_right hx,dite_eq_left hy] at h
    change v+skipLabel b x=a.val at h
    omega
  · change (f x).val=(f y).val at h
    dsimp only [f] at h
    rw [dite_eq_right hx,dite_eq_right hy] at h
    change v+skipLabel b x=v+skipLabel b y at h
    exact skipLabel_injective b hx hy (Nat.add_left_cancel h)

theorem wedge_right_anchor (a : Fin v) (b : Fin w) :
    (wedgeRight a b).toFun b = (wedgeLeft v w).toFun a := by simp [wedgeRight]

theorem wedge_right_nonroot (a : Fin v) (b x : Fin w) (h : x≠b) :
    ((wedgeRight a b).toFun x).val = v+skipLabel b x := by
  simp [wedgeRight,h]

theorem wedge_covers (a : Fin v) (b : Fin w) (x : Fin (v+(w-1))) :
    x∈labels (wedgeLeft v w) ∨ x∈labels (wedgeRight a b) := by
  by_cases h : x.val<v
  · exact .inl ((mem_labels _ _).mpr ⟨⟨x.val,h⟩,Fin.ext rfl⟩)
  · have hlt : x.val-v<w-1 := by
      have hi := x.isLt
      omega
    let i : Fin (w-1) := ⟨x.val-v,hlt⟩
    let y := restoreLabel b i
    apply Or.inr
    apply (mem_labels _ _).mpr
    refine ⟨y,Fin.ext ?_⟩
    rw [wedge_right_nonroot a b y (restoreLabel_ne b i),skip_restored b i]
    change v+(x.val-v)=x.val
    omega

theorem wedge_common (a : Fin v) (b : Fin w) {x : Fin (v+(w-1))}
    (h₁ : x∈labels (wedgeLeft v w)) (h₂ : x∈labels (wedgeRight a b)) :
    x = (wedgeLeft v w).toFun a := by
  obtain ⟨u,hu⟩ := (mem_labels _ _).mp h₁
  obtain ⟨z,hz⟩ := (mem_labels _ _).mp h₂
  by_cases h : z=b
  · rw [h,wedge_right_anchor] at hz
    exact hz.symm
  · have lt : x.val<v := by rw [← hu]; exact u.isLt
    have eq := congrArg Fin.val hz
    rw [wedge_right_nonroot a b z h] at eq
    omega

end BHPT.SmallCore
