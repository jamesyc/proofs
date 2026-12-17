module
public import BHPT.SmallCoreOriginalSelectedCompletion

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.OriginalSelectedCompletion
open Assisted DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n Paper.R Paper.δ β p qual} {A : Z.NativeAuxTape}
  {r : Z.OriginalRows A} {k : Nat} (X : Z.OriginalSelectedCompletion A r k)

local notation "N" => A.U.length
local notation "J" => (fun i : Fin N => Z.exceptionalFamily (A.U.get i))

private theorem weighted_bool_partition (L : List α) (test : α→Bool) (f : α→Nat) :
    mass L f=mass (L.filter test) f+mass (L.filter (fun i => !test i)) f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [h,mass] at ih ⊢ <;> omega

/-- Fixed original cumulative weight carried by one of the two
preselected class schedules. This is prior to any physical search. -/
def sourceTotal (kind : Fin N→Bool) (b : Bool) : Nat :=
  mass ((List.finRange N).filter (fun i=>kind i==b)) (fun i=>mass (r i).date.selected (tipCount (J i)))

def heavyMean (kind : Fin N→Bool) := sourceTotal (r:=r) kind true/N
def lightMean (kind : Fin N→Bool) := sourceTotal (r:=r) kind false/N

theorem mean_total (kind : Fin N→Bool) (pos : 0<N) :
    10000*N≤heavyMean (r:=r) kind+lightMean (r:=r) kind+1 := by
  let h := sourceTotal (r:=r) kind true
  let l := sourceTotal (r:=r) kind false
  have key : mass (List.finRange N) (fun i=>mass (r i).date.selected (tipCount (J i)))=h+l := by
    rw [weighted_bool_partition _ kind]
    simp [h,l,sourceTotal]
  have ge := DegreeLedger.sum_map_le (List.finRange N) (fun _=>10000*N)
    (fun i=>mass (r i).date.selected (tipCount (J i))) (fun i _=>(r i).lower)
  change mass (List.finRange N) (fun _=>10000*N)≤_ at ge
  rw [mass_const,List.length_finRange] at ge
  change (10000*N)*N≤mass (List.finRange N) (fun i=>mass (r i).date.selected (tipCount (J i))) at ge
  rw [key,Nat.mul_comm] at ge
  have m₀ := Nat.mod_add_div h N
  have m₁ := Nat.mod_add_div l N
  have e₀ := Nat.mod_lt h pos
  have e₁ := Nat.mod_lt l pos
  have less : h+l<N*(h/N+l/N+2) := by
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have p := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt ge less)
  change 10000*N≤h/N+l/N+1
  omega

/-- Join actual complementary heavy/light receipts, not separate
optimizers. The projected scalar losses fit the final native Hall test. -/
theorem load_join (kind : Fin N→Bool) (pos : 0<N) {εh εl : Nat}
    (budget : εh+εl+1≤200*N)
    (heavy : ∀ x,heavyMean (r:=r) kind≤
      mass ((List.finRange N).filter kind) (X.originalWeight x)+εh)
    (light : ∀ x,lightMean (r:=r) kind≤
      mass ((List.finRange N).filter (fun i=>!kind i)) (X.originalWeight x)+εl) :
    ∀ x,9800*N≤mass (List.finRange N) (X.originalWeight x) := by
  intro x
  rw [weighted_bool_partition _ kind]
  have a := mean_total (r:=r) kind pos
  have b := heavy x
  have c := light x
  omega

theorem overlap_join (kind : Fin N→Bool) {δh δl : Nat}
    (budget : δh+δl≤20*N)
    (heavy : ∀ y x,x≠y →
      mass ((List.finRange N).filter kind)
        (fun i=>if X.blocked y i then X.originalWeight x i else 0)≤δh)
    (light : ∀ y x,x≠y →
      mass ((List.finRange N).filter (fun i=>!kind i))
        (fun i=>if X.blocked y i then X.originalWeight x i else 0)≤δl) :
    ∀ (cell : Fin N→Fin 3) y x,x∈ExceptionalSelected.incoming cell y →
      mass (List.finRange N) (fun i=>if X.blocked y i then X.originalWeight x i else 0)≤20*N := by
  intro cell y x hx
  have xy : x≠y := fun same => ExceptionalSelected.never_loop cell y
    ((ExceptionalSelected.mem_incoming cell y y).mp (same ▸ hx))
  rw [weighted_bool_partition _ kind]
  exact Nat.le_trans (Nat.add_le_add (heavy y x xy) (light y x xy)) budget

/-- The actual historical auxiliary quote and final selected quote
fit the original side cap by the same layout sparsity inequality. -/
theorem other_tip_room (old new : List (Fin (m+1+p)×Nat)) {y : Fin (m+1+p)}
    (nk : n≤k) (a : forestLoad old y≤10^33*N) (b : forestLoad new y≤10300*N) :
    forestLoad (old++new) y≤k := by
  have count := Z.actual_roster_length A.peel
  have width := Paper.actual_width Z
  have thin : 10^220*N≤n :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans count (Nat.le_add_right _ _))) width
  have cap := Nat.mul_le_mul_right N (show 10^33+10300≤10^220 by decide +kernel)
  rw [Nat.add_mul] at cap
  unfold forestLoad
  rw [mass_append_exact]
  change forestLoad old y+forestLoad new y≤k
  exact Nat.le_trans (Nat.add_le_add a b) (Nat.le_trans cap (Nat.le_trans thin nk))

end BHPT.SmallCore.Regular.Layout.OriginalSelectedCompletion
