module
public import BHPT.PinUniformStock
public import BHPT.StockConcentration
public import BHPT.SmallCoreHall

@[expose] public section

/-! Exact two named positions in a uniform without-replacement
permutation. Two labels are not treated as independent. -/

namespace BHPT.PathCase.Relabel

open AtomPrep.PinSample Coins Nibble BHPT.SmallCore
variable {α : Type} [DecidableEq α]

private theorem pair_zero_left (A : List α) (nd : A.Nodup) {n j k : Nat}
    (fit : n≤A.length) {x y : α} (hx : x∉A) :
    takeMean A n (fun L => atSlot x j L * atSlot y k L) = 0 := by
  rw [uniform_agreement A n nd fit (g := fun _ => 0) ?_,uniform_const]
  intro W _ _ sub
  have q : ¬W[j]? = some x := fun m => hx (sub (List.mem_iff_getElem?.mpr ⟨j,m⟩))
  simp [atSlot,indicator,q]

private theorem pair_zero_right (A : List α) (nd : A.Nodup) {n j k : Nat}
    (fit : n≤A.length) {x y : α} (hy : y∉A) :
    takeMean A n (fun L => atSlot x j L * atSlot y k L) = 0 := by
  have e : (fun L => atSlot x j L * atSlot y k L) =
      (fun L => atSlot y k L * atSlot x j L) := funext fun L => Rat.mul_comm ..
  rw [e,pair_zero_left A nd fit hy]

private theorem one_sum (A : List α) (nd : A.Nodup) (x : α) (hx : x∈A) (c : Rat) :
    (A.map fun a => if a=x then c else 0).sum = c := by
  let p : α → Bool := fun a => decide (a=x)
  have e : (A.filter p).Perm [x] := (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
    (fun a => by simp [p]; exact fun h => h.symm ▸ hx)
  have j : (A.map fun a => if a=x then c else 0).sum = (A.map fun a => if p a then c else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    simp [p]
  rw [j,←sum_filter_as_ite,rat_sum_perm e]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

private theorem two_removed_sum (A : List α) (nd : A.Nodup) {x y : α}
    (hx : x∈A) (hy : y∈A) (xy : x≠y) (c : Rat) :
    (A.map fun a => if a=x ∨ a=y then 0 else c).sum = ((A.length-2:Nat):Rat)*c := by
  let K := [x,y]
  have kd : K.Nodup := by simp [K,xy]
  have sub : K⊆A := by
    intro z hz
    simp only [K,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have ch : (Hall.without A K).length = A.length-2 := by
    have f := Hall.length_without nd kd sub
    change 2+(Hall.without A K).length=A.length at f
    omega
  let p : α → Bool := fun a => decide (a∉K)
  have j : (A.map fun a => if a=x ∨ a=y then 0 else c).sum =
      (A.map fun a => if p a then c else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have c : a∈K ↔ a=x ∨ a=y := by simp [K]
    by_cases b : a=x ∨ a=y
    · have r := c.mpr b
      simp [b,p,r]
    · have r : a∉K := fun h => b (c.mp h)
      simp [b,p,r]
  rw [j,←sum_filter_as_ite,rat_sum_const]
  change ((Hall.without A K).length:Rat)*c = _
  rw [ch]

/-- The joint occupancy of two different named positions by two
different actual sites has probability exactly 1/(m(m-1)). -/
theorem slots_uniform_pair (A : List α) (n j k : Nat) (nd : A.Nodup)
    (fit : n≤A.length) (order : j<k) (live : k<n) {x y : α}
    (hx : x∈A) (hy : y∈A) (xy : x≠y) :
    takeMean A n (fun W => atSlot x j W * atSlot y k W) =
      (A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹) := by
  induction n generalizing A j k with
  | zero => omega
  | succ n ih =>
    have nonempty := List.ne_nil_of_mem hx
    rw [prefix_round _ _ _ nonempty]
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero =>
        have branch (a : α) (ha : a∈A) :
            takeMean (A.erase a) n (fun W => atSlot x 0 (a::W) * atSlot y (k+1) (a::W)) =
              if a=x then (((A.length-1:Nat):Rat)⁻¹) else 0 := by
          have f : n≤(A.erase a).length := by rw [List.length_erase_of_mem ha]; omega
          have e : (fun W => atSlot x 0 (a::W) * atSlot y (k+1) (a::W)) =
              (fun W => indicator (decide (a=x))*atSlot y k W) := by
            funext W
            simp only [atSlot,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq]
          rw [e,uniform_scale]
          by_cases b : a=x
          · subst a
            have hy' : y ∈ A.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
            rw [slot_uniform _ _ _ (nd.erase _) f (by omega) hy',List.length_erase_of_mem hx]
            simp [indicator]
          · simp [b,indicator]
        rw [List.map_congr_left branch,one_sum A nd x hx]
      | succ j =>
        have branch (a : α) (ha : a∈A) :
            takeMean (A.erase a) n (fun W => atSlot x (j+1) (a::W) * atSlot y (k+1) (a::W)) =
              if a=x ∨ a=y then 0 else (((A.length-1:Nat):Rat)⁻¹) * (((A.length-2:Nat):Rat)⁻¹) := by
          have f : n≤(A.erase a).length := by rw [List.length_erase_of_mem ha]; omega
          change takeMean (A.erase a) n (fun W => atSlot x j W * atSlot y k W) = _
          by_cases hit : a=x ∨ a=y
          · rw [ite_eq_left hit]
            rcases hit with e | e
            · subst a
              exact pair_zero_left (A.erase x) (nd.erase _) f nd.not_mem_erase
            · subst a
              exact pair_zero_right (A.erase y) (nd.erase _) f nd.not_mem_erase
          · rw [ite_eq_right hit]
            have a1 : x∈A.erase a := (List.mem_erase_of_ne (fun h => hit (.inl h.symm))).mpr hx
            have a2 : y∈A.erase a := (List.mem_erase_of_ne (fun h => hit (.inr h.symm))).mpr hy
            rw [ih _ _ _ (nd.erase _) f (by omega) (by omega) a1 a2,List.length_erase_of_mem ha]
            congr 2
        rw [List.map_congr_left branch,two_removed_sum A nd hx hy xy]
        have c : 0<((A.length-2:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
        rw [← Rat.mul_assoc ((A.length-2:Nat):Rat),Rat.mul_comm ((A.length-2:Nat):Rat)]
        rw [Rat.mul_assoc ((A.length-1:Nat):Rat)⁻¹,
          Rat.mul_inv_cancel _ (Rat.ne_of_gt c),Rat.mul_one]

end BHPT.PathCase.Relabel
