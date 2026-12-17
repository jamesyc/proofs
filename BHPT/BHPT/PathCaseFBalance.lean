module
public import BHPT.PathCaseFStep

@[expose] public section

/-! Scalar control of the deterministic correction loop:
side-zero sums force an opposite-sign pair, and each legitimate
even update preserves side sums and decreases the actual debt. -/

namespace BHPT.PathCase
open SmallCore
variable {v : Nat}

def sideList (s : Fin v→Bool) (z : Bool) : List (Fin v) :=
  (List.finRange v).filter fun x => s x == z

@[simp] theorem in_sideList (s : Fin v→Bool) (z : Bool) (x : Fin v) :
    x∈sideList s z ↔ s x=z := by simp [sideList]

def sideSum (s : Fin v→Bool) (d : Fin v→Int) (z : Bool) : Int :=
  ((sideList s z).map d).sum

private theorem sum_nonneg (X : List α) (d : α→Int) (nn : ∀ x∈X,0≤d x) :
    0≤(X.map d).sum := by
  induction X with
  | nil => simp
  | cons a X ih =>
    have h := nn a (by simp)
    have t := ih (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem strict_sum {X : List α} {d : α→Int} (nonneg : ∀ x∈X,0≤d x) {a : α}
    (m : a∈X) (p : 0<d a) : 0<(X.map d).sum := by
  induction X with
  | nil => simp at m
  | cons x X ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with eq|rem
    · subst x
      have r := sum_nonneg X d (fun z hz => nonneg z (List.mem_cons_of_mem _ hz))
      omega
    · have l := nonneg x (by simp)
      have r := ih (fun z hz => nonneg z (List.mem_cons_of_mem _ hz)) rem
      omega

private theorem neg_sum (X : List α) (d : α→Int) :
    (X.map fun x => -d x).sum = -((X.map d).sum) := by
  induction X with
  | nil => rfl
  | cons a X ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- A nonzero even discrepancy with balanced side sums has an
actual positive and negative host on one and the same side. -/
theorem opposite_sites (s : Fin v→Bool) (d : Fin v→Int)
    (balanced : ∀ z,sideSum s d z=0) (even : ∀ x,d x%2=0)
    (debt : ∃ x,d x≠0) :
    ∃ u w,s u=s w ∧ u≠w ∧ 2≤d u ∧ d w≤-2 := by
  obtain ⟨x,nx⟩ := debt
  let X := sideList s (s x)
  have m : x∈X := (in_sideList s (s x) x).mpr rfl
  have n := balanced (s x)
  change (X.map d).sum=0 at n
  have evenx := even x
  by_cases h : 0<d x
  · have W : ∃ w∈X,d w<0 := by
      apply Classical.byContradiction
      intro z
      have bad : ∀ j∈X,0≤d j := fun j hm => by
        by_cases p : d j<0
        · exact False.elim (z ⟨j,hm,p⟩)
        · omega
      have con := strict_sum bad m h
      omega
    obtain ⟨w,wm,p⟩ := W
    have ep := even w
    refine ⟨x,w,((in_sideList ..).mp wm).symm,?_,by omega,by omega⟩
    intro e
    rw [←e] at p
    omega
  · have W : ∃ u∈X,0<d u := by
      apply Classical.byContradiction
      intro z
      have bad : ∀ j∈X,0≤-d j := fun j hm => by
        by_cases p : 0<d j
        · exact False.elim (z ⟨j,hm,p⟩)
        · omega
      have con := strict_sum (d := fun x => -d x) bad m (by omega)
      rw [neg_sum] at con
      omega
    obtain ⟨u,um,p⟩ := W
    have ep := even u
    refine ⟨u,x,(in_sideList ..).mp um,?_,by omega,by omega⟩
    intro e
    rw [e] at p
    omega

private theorem mapped_sum_perm (f : α→Int) {X Y : List α} (p : X.Perm Y) :
    (X.map f).sum=(Y.map f).sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]
  | swap a b L => simp [Int.add_left_comm]
  | trans p q ih jh => exact ih.trans jh

/-- Updates at the actual two selected labels keep all side sums
unchanged. If both labels are off the queried side the terms agree
pointwise; if both are on it the two corrections cancel exactly. -/
theorem sideSum_preserved (s : Fin v→Bool) (d e : Fin v→Int) (u w : Fin v)
    (sep : u≠w) (same : s u=s w)
    (update : ∀ x,e x=d x-(if x=u then 2 else if x=w then -2 else 0)) (z : Bool) :
    sideSum s e z=sideSum s d z := by
  unfold sideSum
  let X := sideList s z
  change (X.map e).sum=(X.map d).sum
  by_cases h : s u=z
  · have uX : u∈X := (in_sideList ..).mpr h
    have wX : w∈X := (in_sideList ..).mpr (same.symm.trans h)
    let W := Hall.without X [u,w]
    have nd : X.Nodup := (List.nodup_finRange _).filter _
    have per : ([u,w]++W).Perm X := Hall.perm_without nd (by simp [sep])
      (fun x hx => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl
        · exact uX
        · exact wX)
    have side : (W.map e).sum=(W.map d).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have a := (Hall.mem_without.mp hx).2
      have a₁ : x≠u := fun h => a (by simp [h])
      have a₂ : x≠w := fun h => a (by simp [h])
      simp [update,a₁,a₂]
    have k := mapped_sum_perm e per
    have b := mapped_sum_perm d per
    simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons] at k b
    have eu : e u=d u-2 := by simp [update]
    have ew : e w=d w+2 := by simp [update,sep.symm,Int.sub_eq_add_neg]
    rw [←k,←b,side,eu,ew]
    omega
  · have hu : u∉X := fun x => h ((in_sideList ..).mp x)
    have hw : w∉X := fun x => h (same.trans ((in_sideList ..).mp x))
    apply congrArg List.sum
    apply List.map_congr_left
    intro x xX
    have u' : x≠u := fun f => hu (f ▸ xX)
    have w' : x≠w := fun f => hw (f ▸ xX)
    simp [update,u',w']

theorem even_update (d e : Fin v→Int) (u w : Fin v)
    (even : ∀ x,d x%2=0)
    (update : ∀ x,e x=d x-(if x=u then 2 else if x=w then -2 else 0)) :
    ∀ x,e x%2=0 := by
  intro x
  rw [update]
  by_cases h : x=u
  · rw [ite_eq_left h,Int.sub_emod_right]
    exact even x
  · rw [ite_eq_right h]
    by_cases k : x=w
    · rw [ite_eq_left k,show d x-(-2:Int)=d x+2 by omega,Int.add_emod_right]
      exact even x
    · rw [ite_eq_right k,Int.sub_zero]
      exact even x

end BHPT.PathCase
