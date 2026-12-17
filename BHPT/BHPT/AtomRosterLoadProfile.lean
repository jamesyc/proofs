module
public import BHPT.AtomLastHubInsertion
public import BHPT.AtomLoadLaws

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open PinColor Coins Nibble
variable {v g : Nat}

theorem LastHubInsertion.exceptional_budget {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) (k D : Nat) (k0 : 0<k) (kLast : k≤S.last.pins)
    (nD : n≤D*k) (host : ∀ y,hostPinLoad C y≤2*n-1)
    (guest : ∀ i,guestPinLoad C i≤n) : S.exceptional.length≤admissionLimit D := by
  obtain ⟨a,b⟩ := hub_degree_from_prefix S.prior n k D k0 nD
    (fun h m => Nat.le_trans kLast (S.older h m))
    (fun y => Nat.le_trans (S.loadBelow y) (host y))
    (fun i => Nat.le_trans (S.guestBelow i) (guest i))
  exact Nat.le_trans S.exceptional_count (hub_admission_size S.prior S.last.guest D (2*D) a b)

theorem LastHubInsertion.prior_average_credit {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) (A : Nat) (vA : A≤v) (small : S.exceptional.length≤A)
    (host : hostPinLoad C x≤2*n) :
    let b := hostPinLoad S.prior x
    b*v≤(C.map HubPlacement.pins).sum+2*n*A := by
  let b := hostPinLoad S.prior x
  let t := fun y : Fin v => decide (b≤hostPinLoad C y)
  have mask : (fun y => !(t y))=fun y => decide (hostPinLoad C y<b) := by
    funext y
    by_cases a : b≤hostPinLoad C y
    · have h : ¬hostPinLoad C y<b := Nat.not_lt_of_ge a
      simp [t,a,h]
    · have h : hostPinLoad C y<b := by omega
      simp [t,a,h]
  have size := (List.filter_append_perm t (List.finRange v)).length_eq
  rw [List.length_append,List.length_finRange,mask] at size
  change ((List.finRange v).filter t).length+S.exceptional.length=v at size
  have good : v-A≤((List.finRange v).filter t).length := by omega
  have m := DegreeLedger.sum_map_le (List.finRange v)
    (fun y => if t y then b else 0) (hostPinLoad C) (fun y _ => by
      by_cases q : t y=true
      · rw [ite_eq_left q]
        exact of_decide_eq_true q
      · rw [ite_eq_right q]
        exact Nat.zero_le _)
  rw [AtomPrep.sum_if_const_nat,List.countP_eq_length_filter,host_load_total] at m
  have low := Nat.le_trans (Nat.mul_le_mul_right b good) m
  have cap := Nat.mul_le_mul_right A (Nat.le_trans (S.loadBelow x) host)
  change b*A≤_ at cap
  have q := Nat.add_le_add low cap
  rw [Nat.mul_comm b A,←Nat.add_mul,Nat.sub_add_cancel vA,Nat.mul_comm v b] at q
  exact q

def rosterLoadProfile (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v) : LoadProfile v where
  load y := (n:Rat)⁻¹*(hostPinLoad H y:Rat)
  mean := (v:Rat)⁻¹*((n:Rat)⁻¹*((H.map HubPlacement.pins).sum:Rat))
  mean_exact := by
    have a := cast_sum_nat (List.map (hostPinLoad H) (List.finRange v))
    rw [host_load_total,List.map_map,Function.comp_def] at a
    rw [rat_sum_map_scale,←a,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.one_mul]

theorem roster_profile_stock_floor (H : List (HubPlacement v g)) (n : Nat) (v0 : 0<v)
    (n0 : 0<n) (θ : Rat)
    (mass : ((H.map HubPlacement.pins).sum:Rat)≤(1-θ)*(n:Rat)*(v:Rat)) :
    θ≤(rosterLoadProfile H n v0).stock := by
  have h := Rat.mul_le_mul_of_nonneg_left mass
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)))
  have a := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))
  have hn : (n:Rat)⁻¹*((1-θ)*(n:Rat)*(v:Rat))=(1-θ)*(v:Rat) := by
    calc
      _ = (1-θ)*((n:Rat)*(n:Rat)⁻¹)*(v:Rat) := by grind
      _ = _ := by rw [b,Rat.mul_one]
  rw [hn] at h
  have p := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have hv : (v:Rat)⁻¹*((1-θ)*(v:Rat))=1-θ := by
    calc
      _ = (1-θ)*((v:Rat)*(v:Rat)⁻¹) := by grind
      _ = _ := by rw [a,Rat.mul_one]
  rw [hv] at p
  change θ≤1-(v:Rat)⁻¹*((n:Rat)⁻¹*((H.map HubPlacement.pins).sum:Rat))
  grind

theorem LastHubInsertion.normalized_prior_upper {C : List (HubPlacement v g)} {x : Fin v} {n : Nat}
    (S : LastHubInsertion C x n) (A : Nat) (vA : A≤v) (small : S.exceptional.length≤A)
    (host : hostPinLoad C x≤2*n) (v0 : 0<v) (n0 : 0<n) :
    (n:Rat)⁻¹*(hostPinLoad S.prior x:Rat)≤
      (rosterLoadProfile C n v0).mean+2*(A:Rat)*(v:Rat)⁻¹ := by
  have a := S.prior_average_credit A vA small host
  have q := Rat.natCast_le_natCast.mpr a
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at q
  have N := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr n0))
  have V := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  have b := Rat.mul_le_mul_of_nonneg_left q
    (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr n0)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))))
  change _≤(v:Rat)⁻¹*((n:Rat)⁻¹*((C.map HubPlacement.pins).sum:Rat))+_
  grind

end BHPT.AtomPrep.PinMerge
