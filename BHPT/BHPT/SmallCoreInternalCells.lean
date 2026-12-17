module
public import BHPT.SmallCoreInternalHall

@[expose] public section

/-! The 21-cell internal orientation. Every head sees incoming
tails from at most twelve actual cells, regardless of how the three
neutral offsets are oriented. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs MaskCoins.GlobalPools.CyclicCells

def offset (u v : Fin 21) : Fin 21 :=
  ⟨(v.val+21-u.val)%21,Nat.mod_lt _ (by decide)⟩

def forced (u v : Fin 21) : Prop := 2≤(offset u v).val ∧ (offset u v).val≤10

instance (u v : Fin 21) : Decidable (forced u v) := by
  unfold forced
  infer_instance

theorem reverse_offset (u v : Fin 21) :
    (offset u v).val+(offset v u).val=0 ∨ (offset u v).val+(offset v u).val=21 := by
  unfold offset
  dsimp only []
  have l := u.isLt
  have h := v.isLt
  omega

theorem forced_excludes_reverse {u v : Fin 21} (f : forced u v) : ¬forced v u := by
  have a := reverse_offset u v
  unfold forced at *
  omega

def toward {b : Nat} (x y : Fin b) : Prop :=
  if forced (label x) (label y) then True
  else if forced (label y) (label x) then False else x.val<y.val

instance {b : Nat} (x y : Fin b) : Decidable (toward x y) := by
  unfold toward
  infer_instance

theorem toward_oneway {b : Nat} {x y : Fin b} (e : toward x y) : ¬toward y x := by
  unfold toward at *
  by_cases l : forced (label x) (label y)
  · simp [l,forced_excludes_reverse l]
  · by_cases r : forced (label y) (label x)
    · simp [l,r] at e
    · simp [l,r] at e ⊢
      omega

theorem toward_total {b : Nat} {x y : Fin b} (ne : x≠y) : toward x y ∨ toward y x := by
  unfold toward
  by_cases l : forced (label x) (label y)
  · simp [l]
  · by_cases r : forced (label y) (label x)
    · simp [l,r]
    · simp [l,r]
      have h : x.val≠y.val := fun eq => ne (Fin.ext eq)
      omega

def incomingOffsets : List (Fin 21) := [0,1,2,3,4,5,6,7,8,9,10,20]

theorem small_or_twenty : ∀ z : Fin 21,z.val≤10 ∨ z.val=20→z∈incomingOffsets := by
  decide +kernel

theorem incoming_contains {b : Nat} {x y : Fin b} (e : toward x y) :
    offset (label x) (label y)∈incomingOffsets := by
  have a := reverse_offset (label x) (label y)
  have i0 := (offset (label x) (label y)).isLt
  have j0 := (offset (label y) (label x)).isLt
  unfold toward at e
  apply small_or_twenty
  by_cases yes : forced (label x) (label y)
  · exact .inl yes.2
  · have no : ¬forced (label y) (label x) := by
      intro l
      simp [yes,l] at e
    unfold forced at yes no
    omega

theorem offset_injective (v : Fin 21) {x y : Fin 21}
    (same : offset x v=offset y v) : x=y := by
  have z := congrArg Fin.val same
  unfold offset at z
  dsimp only [] at z
  have xh := x.isLt
  have yh := y.isLt
  have vh := v.isLt
  exact Fin.ext (by omega)

def incomingCells (v : Fin 21) : List (Fin 21) :=
  (List.finRange 21).filter (fun u => decide (offset u v∈incomingOffsets))

theorem incoming_cells_nodup (v : Fin 21) : (incomingCells v).Nodup :=
  (List.nodup_finRange _).filter _

theorem incoming_cells_count (v : Fin 21) : (incomingCells v).length≤12 := by
  have nd : ((incomingCells v).map (fun u => offset u v)).Nodup :=
    List.pairwise_map.mpr ((incoming_cells_nodup v).imp (fun neq eq => neq (offset_injective v eq)))
  have sub : ((incomingCells v).map (fun u => offset u v))⊆incomingOffsets := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  have h := nd.length_le_of_subset sub
  rw [List.length_map] at h
  exact h

theorem incoming_cells_has {b : Nat} {x y : Fin b} (e : toward x y) : label x∈incomingCells (label y) :=
  List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (incoming_contains e)⟩

theorem incoming_weight {b : Nat} (tails : List (Fin b)) (y : Fin b)
    (w : Fin b→Rat) (any : ∀ x∈tails,toward x y) (t : Rat) (t0 : 0≤t)
    (stock : ∀ j,rowMass (bucket tails label j) w≤(49:Rat)/1000*t) :
    rowMass tails w≤(59:Rat)/100*t := by
  let C := incomingCells (label y)
  have h := rowMass_groups C (incoming_cells_nodup _) tails label w
    (fun x xm => incoming_cells_has (any x xm))
  rw [←h]
  have bound := rowMass_le C _ (fun _ => (49:Rat)/1000*t) (fun j _ => stock j)
  rw [rowMass_const] at bound
  have n := Rat.natCast_le_natCast.mpr (incoming_cells_count (label y))
  have z : 0≤(49:Rat)/1000*t := Rat.mul_nonneg (by decide +kernel) t0
  have cap := Rat.mul_le_mul_of_nonneg_left n z
  change (49:Rat)/1000*t*(C.length:Rat)≤(49:Rat)/1000*t*(12:Rat) at cap
  grind

end BHPT.SmallCore.BlockEligibility.Internal
