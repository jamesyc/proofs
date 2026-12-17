module
public import BHPT.SmallCoreOrdinaryLargeAnchor

@[expose] public section

/-! The hard/protected tests have unit jumps. Certify their joint
product bill by an integer power of two, avoiding logarithms. -/
namespace BHPT.SmallCore
open SlotJoin ForestRun

namespace OrdinaryScalar

theorem mul_pow_le {a b c d : Rat} (ha : a≤b) (hc : c≤d)
    (a0 : 0≤a) (c0 : 0≤c) : a*c≤b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha c0)
    (Rat.mul_le_mul_of_nonneg_left hc (Rat.le_trans a0 ha))

theorem pow_le_base {a b : Rat} (a0 : 0≤a) (ab : a≤b) (n : Nat) : a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact mul_pow_le ih ab (Rat.pow_nonneg a0) a0

theorem pow_sum (q : Rat) (q0 : q≠0) (x y : Nat) : q^(x+y)=q^x*q^y := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add q0,Rat.zpow_natCast,Rat.zpow_natCast]

theorem pow_repeat (q : Rat) (q0 : q≠0) (x y : Nat) : q^(x*y)=(q^x)^y := by
  induction y with
  | zero => simp
  | succ y ih => rw [Nat.mul_succ,pow_sum q q0,ih,Rat.pow_succ]

private theorem pow_one_const (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ,ih,Rat.one_mul]

theorem power_mono {q : Rat} (one : 1≤q) {x y : Nat} (hle : x≤y) : q^x≤q^y := by
  have q0 : 0<q := by grind
  have eq : y=x+(y-x) := by omega
  have onePow := pow_le_base (by decide : (0:Rat)≤1) one (y-x)
  rw [pow_one_const] at onePow
  have h := Rat.mul_le_mul_of_nonneg_left onePow (Rat.pow_nonneg (Rat.le_of_lt q0) : 0≤q^x)
  rw [Rat.mul_one,←pow_sum q (Rat.ne_of_gt q0),←eq] at h
  exact h

end OrdinaryScalar
open OrdinaryScalar

private theorem contact_units (A : List (Fin w)) (floor : Nat) (floorPos : 0<floor)
    (β : Rat) (β0 : 0≤β) (cap : (A.length:Rat)/(floor:Rat)≤β)
    (W : List Nat) (unit : ∀ b∈W,b≤1) :
    contactPrice A floor 2 W≤(1+β)^W.sum := by
  induction W with
  | nil => simp [contactPrice]
  | cons b W ih =>
    have a0 : 0≤(A.length:Rat)/(floor:Rat) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr floorPos)))
    have bn : b≤1 := unit b List.mem_cons_self
    have factor : 1+((2:Rat)^b-1)*((A.length:Rat)/(floor:Rat))≤(1+β)^b := by
      cases b with
      | zero => simp [Rat.sub_self,Rat.zero_mul,Rat.add_zero]
      | succ n =>
        have h : n=0 := by omega
        subst n
        have fact : ((2:Rat)^1-1)=1 := by decide +kernel
        rw [fact,Rat.one_mul,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
        exact Rat.add_le_add_left.mpr cap
    have rest := ih (fun x hx => unit x (List.mem_cons_of_mem _ hx))
    have non0 := contactPrice_nonneg A floor 2 floorPos (by decide) W
    have fac0 : 0≤1+((2:Rat)^b-1)*((A.length:Rat)/(floor:Rat)) := by
      have b1 : 1≤(2:Rat)^b := by
        have t := pow_le_base (by decide : (0:Rat)≤1) (by decide : (1:Rat)≤2) b
        rwa [pow_one_const] at t
      have pos := Rat.mul_nonneg (show 0≤(2:Rat)^b-1 by grind) a0
      grind
    change (1+((2:Rat)^b-1)*((A.length:Rat)/(floor:Rat)))*contactPrice A floor 2 W≤_
    rw [List.sum_cons,pow_sum _ (by grind : (1+β:Rat)≠0)]
    exact mul_pow_le factor rest fac0 non0

private theorem protected_product (A : List (Fin w)) (floor : Nat) (floorPos : 0<floor)
    (β : Rat) (β0 : 0≤β) (cap : (A.length:Rat)/(floor:Rat)≤β)
    (K h : Nat) (block : ((200*K : Nat):Rat)*β≤1/4) (W : List Nat)
    (unit : ∀ b∈W,b≤1) (stock : W.sum≤2*K*h) :
    contactPrice A floor 2 W≤(2:Rat)^(h/100+1) := by
  have upper := RatBounds.power_upper (200*K) β0 (by grind)
  have pos := RatBounds.nat_mul_nonneg (200*K) β0
  have sq := RatBounds.square_mono pos block
  have one : 1≤1+β := by grind
  have t : (1+β)^(200*K)≤2 := by grind
  have hlim : h≤100*(h/100+1) := by omega
  have sz := Nat.le_trans stock (Nat.mul_le_mul_left (2*K) hlim)
  have reorder : (2*K)*(100*(h/100+1))=(200*K)*(h/100+1) := by
    calc
      _ = (2*100)*(K*(h/100+1)) := by ac_rfl
      _ = _ := (Nat.mul_assoc 200 K (h/100+1)).symm
  rw [reorder] at sz
  calc
    _ ≤ (1+β)^W.sum := contact_units A floor floorPos β β0 cap W unit
    _ ≤ (1+β)^((200*K)*(h/100+1)) := power_mono one sz
    _ = ((1+β)^(200*K))^(h/100+1) := pow_repeat _ (by grind) _ _
    _ ≤ _ := pow_le_base (Rat.pow_nonneg (by grind : (0:Rat)≤1+β)) t _

namespace OrdinaryScalar

theorem sum_bound_rat (L : List α) (f : α→Rat) (c : Rat) (le : ∀ x∈L,f x≤c) :
    (L.map f).sum≤(L.length:Rat)*c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.add_mul]
    have ha := le a List.mem_cons_self
    have hL := ih (fun x hx => le x (List.mem_cons_of_mem _ hx))
    grind

end OrdinaryScalar

namespace OrdinarySlots
variable {G : Tree} {K r : Nat} (S : OrdinarySlots G K r)

/-- Direct protected-price calibration. With h actual anchor slots an
integer guard 4p ≤ 2^(floor(h/10)-floor(h/100)) suffices to give the
whole protected union bill ≤1/2. -/
theorem dyadic_guard_price (p : Nat) (p0 : 0<p)
    (R : List (Edge w)) (len : R.length≤p) (forest : List (Fin G.order))
    (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (floor : Nat) (floorPos : 0<floor)
    (β : Rat) (β0 : 0≤β) (block : ((200*K : Nat):Rat)*β≤1/4)
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (guard : 4*p≤2^((anchorSlots G S.slots anchor).length/10-
                          (anchorSlots G S.slots anchor).length/100)) :
    priceRoster (anchorSlots G S.slots anchor) forest miss R floor 2
      ((anchorSlots G S.slots anchor).length/5)≤1/2 := by
  let L := anchorSlots G S.slots anchor
  let h := L.length
  let W := forest.map (contactCount G (vertices L))
  let k := (h/5)/2+1
  let m := h/100+1
  let t := h/10-h/100
  have eq : k=m+t := by dsimp [k,m,t]; omega
  have unit : ∀ b∈W,b≤1 := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact protected_weight_one G S.induced anchor x (fun e he ea =>
      S.outside_not_slot anchor anchorOutside (mem_vertices.mpr ⟨e,he,ea⟩))
      (fun e he ex => S.outside_not_slot x (low x hx) (mem_vertices.mpr ⟨e,he,ex⟩)) (apart x hx)
  have stock : W.sum≤2*K*h := slot_contact_stock G (anchorSlots_induced G S.induced anchor) forest fn
  have rise := Rat.natCast_le_natCast.mpr guard
  rw [Rat.natCast_mul,Rat.natCast_pow] at rise
  change (4:Rat)*(p:Rat)≤(2:Rat)^t at rise
  have pp : 0<(p:Rat) := Rat.natCast_pos.mpr p0
  have qpos : 0<(2:Rat)^t := Rat.pow_pos (by decide)
  have each (e : Edge w) (he : e∈R) :
      twoPrice (miss e.low) (miss e.high) floor 2 W (h/5)≤((2:Rat)*(p:Rat))⁻¹ := by
    have left := protected_product (miss e.low) floor floorPos β β0
      (hit _ (mem_vertices.mpr ⟨e,he,.inl rfl⟩)) K h block W unit stock
    have right := protected_product (miss e.high) floor floorPos β β0
      (hit _ (mem_vertices.mpr ⟨e,he,.inr rfl⟩)) K h block W unit stock
    have bound := Rat.le_trans (Rat.add_le_add_right.mpr left) (Rat.add_le_add_left.mpr right)
    have qn : 0<(2:Rat)^k := Rat.pow_pos (by decide)
    have consumed := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt (Rat.inv_pos.mpr qn))
    let Q := (2:Rat)^k
    let V := (2:Rat)^m
    let D := (2:Rat)*(p:Rat)
    have den : 0<D := Rat.mul_pos (by decide) pp
    have qeq : Q=V*((2:Rat)^t) := by
      change (2:Rat)^k=(2:Rat)^m*(2:Rat)^t
      rw [eq,pow_sum _ (by decide)]
    have V0 : 0≤V := Rat.pow_nonneg (by decide)
    have scaled := Rat.mul_le_mul_of_nonneg_left rise V0
    have price1 : V+V≤Q*D⁻¹ := by
      apply Rat.le_of_mul_le_mul_left (c:=D) _ den
      have cancel : D*(Q*D⁻¹)=Q := by
        have mix : D*(Q*D⁻¹)=Q*(D*D⁻¹) := by grind
        rw [mix,Rat.mul_inv_cancel _ (Rat.ne_of_gt den),Rat.mul_one]
      have lhs : D*(V+V)=V*((4:Rat)*(p:Rat)) := by dsimp only [D]; grind
      rw [cancel,lhs,qeq]
      exact scaled
    have price2 : Q⁻¹*(V+V)≤D⁻¹ := by
      apply Rat.le_of_mul_le_mul_left (c:=Q) _ qn
      rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt qn),Rat.one_mul]
      exact price1
    exact Rat.le_trans consumed price2
  have bill := sum_bound_rat R _ _ each
  have len' := Rat.natCast_le_natCast.mpr len
  have denPos : 0<(2:Rat)*(p:Rat) := Rat.mul_pos (by decide) pp
  have upper := Rat.mul_le_mul_of_nonneg_right len' (Rat.le_of_lt (Rat.inv_pos.mpr denPos))
  have eqFinal : (p:Rat)*((2:Rat)*(p:Rat))⁻¹=(1:Rat)/2 := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_left (c := (2:Rat)*(p:Rat)) _ denPos
      have mix : ((2:Rat)*(p:Rat))*((p:Rat)*((2:Rat)*(p:Rat))⁻¹)
          =(p:Rat)*(((2:Rat)*(p:Rat))*((2:Rat)*(p:Rat))⁻¹) := by grind
      rw [mix,Rat.mul_inv_cancel _ (Rat.ne_of_gt denPos),Rat.mul_one]
      grind
    · apply Rat.le_of_mul_le_mul_left (c := (2:Rat)*(p:Rat)) _ denPos
      have mix : ((2:Rat)*(p:Rat))*((p:Rat)*((2:Rat)*(p:Rat))⁻¹)
          =(p:Rat)*(((2:Rat)*(p:Rat))*((2:Rat)*(p:Rat))⁻¹) := by grind
      rw [mix,Rat.mul_inv_cancel _ (Rat.ne_of_gt denPos),Rat.mul_one]
      grind
  exact Rat.le_trans bill (Rat.le_trans upper (eqFinal ▸ Rat.le_refl))

/-- Complete large-anchor ordinary row selection from actual finite-space
inputs and one integer dyadic guard. Neither risk price is a premise. -/
theorem select_large_anchor_dyadic {H : Graph w} (p : Nat) (p0 : 0<p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (j : Nat) (cap : (2*K)*j≤p/25)

    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (hpos : 0<(anchorSlots G S.slots anchor).length)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000)
    (guard : 4*p≤2^((anchorSlots G S.slots anchor).length/10-
                          (anchorSlots G S.slots anchor).length/100)) :
    ∃ tr,run.Reached tr ∧ ∀ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  let h := (anchorSlots G S.slots anchor).length
  let W := (forest.map (contactCount G (vertices S.slots))).sum
  have hstock := slot_contact_stock G S.induced forest fn
  change W≤2*K*S.slots.length at hstock
  have wr : W≤(2*K)*p := Nat.le_trans hstock
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_eq S.size) rp))
  have wcast := Rat.natCast_le_natCast.mpr wr
  rw [Rat.natCast_mul] at wcast
  have drift := Rat.mul_le_mul_of_nonneg_left wcast β0
  have fixed := Rat.mul_le_mul_of_nonneg_right budget (Rat.natCast_nonneg (a := p))
  have paid : β*(W:Rat)≤(p:Rat)/1000000000000 := by grind
  have block : ((200*K : Nat):Rat)*β≤1/4 := by
    rw [show 200*K=100*(2*K) by omega,Rat.natCast_mul,Rat.mul_assoc]
    grind
  have sizeP : R.length≤p := Nat.le_trans (Nat.le_of_eq same) rp
  have full := S.dyadic_guard_price p p0 R sizeP forest fn anchor low apart anchorOutside
    miss floor floorPos β β0 block hit guard
  have reserve : h/10+h/5≤h := by omega
  refine S.select_large_anchor_finish p p0 rp large R same rn matching available forest fn anchor
    miss run floor floorPos enough 2 (by decide) β β0 β1 j (h/5) cap hit hpos top paid reserve ?_
  exact Rat.le_trans full (by decide +kernel)



theorem large_anchor_dyadic {H : Graph w} (p : Nat) (p0 : 0<p) (rp : r≤p) (large : p/3<r)
    (R : List (Edge w)) (same : R.length=r) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin G.order)) (fn : forest.Nodup) (anchor : Fin G.order)
    (low : ∀ x∈forest,x∈S.outside) (apart : ∀ x∈forest,x≠anchor)
    (anchorOutside : anchor∈S.outside)
    (miss : Fin w→List (Fin w)) (run : ForestRun w forest.length)
    (floor : Nat) (floorPos : 0<floor) (enough : run.enough floor)
    (β : Rat) (β0 : 0≤β) (β1 : β≤1)
    (j : Nat) (cap : (2*K)*j≤p/25)
    (real : ∀ tr,run.Reached tr → Nonempty (S.ForestTrace H R forest miss j tr))
    (hit : ∀ y∈vertices R,((miss y).length:Rat)/(floor:Rat)≤β)
    (hpos : 0<(anchorSlots G S.slots anchor).length)
    (top : ∀ x∈forest,contactCount G (vertices S.slots) x≤(anchorSlots G S.slots anchor).length)
    (budget : ((2*K : Nat):Rat)*β≤1/1000000000000)
    (guard : 4*p≤2^((anchorSlots G S.slots anchor).length/10-
                          (anchorSlots G S.slots anchor).length/100)) :
    ∃ tr,run.Reached tr ∧ ∃ A : S.ForestTrace H R forest miss j tr,Nonempty (S.Installed A.place R) := by
  exact S.use_selected (S.select_large_anchor_dyadic p p0 rp large R same rn matching available
    forest fn anchor low apart anchorOutside miss run floor floorPos enough β β0 β1 j cap hit 
    hpos top budget guard) real

end OrdinarySlots
end BHPT.SmallCore
