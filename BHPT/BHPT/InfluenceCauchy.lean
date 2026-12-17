module
public import BHPT.NibblePairCharge

@[expose] public section

namespace BHPT.Nibble

open Coins
variable {α β : Type}

theorem rat_sum_map_sub (L : List α) (f g : α→Rat) :
    (L.map fun x => f x-g x).sum=(L.map f).sum-(L.map g).sum := by
  induction L with
  | nil => exact Rat.sub_self.symm
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih]; grind

theorem rat_cauchy (L : List α) (f : α→Rat) :
    (L.map f).sum*(L.map f).sum≤(L.length:Rat)*(L.map fun x => f x*f x).sum := by
  induction L with
  | nil =>
    change (0:Rat)*0≤0*0
    grind
  | cons a L ih =>
    let x := f a
    let N := (L.length:Rat)
    let S := (L.map f).sum
    let Q := (L.map fun x => f x*f x).sum
    have non x : 0≤(f x-f a)*(f x-f a) := by
      by_cases h : 0≤f x-f a
      · exact Rat.mul_nonneg h h
      · have h' : 0≤-(f x-f a) := by grind
        have hh := Rat.mul_nonneg h' h'
        grind
    have na := sum_nonneg L (fun y => (f y-f a)*(f y-f a)) (fun y _ => non y)
    have rewrite' : (L.map fun y => (f y-f a)*(f y-f a)).sum = Q - (2*x*S) + N*(x*x) := by
      have e : (fun y => (f y-f a)*(f y-f a)) =
          (fun y => f y*f y-2*x*f y+x*x) := funext (fun y => by dsimp [x]; grind)
      rw [e,rat_sum_map_add,rat_sum_map_sub,rat_sum_map_scale,rat_sum_const]
    rw [rewrite'] at na
    change S*S≤N*Q at ih
    simp only [List.map_cons,List.length_cons,List.sum_cons,Rat.natCast_add]
    change (x+S)*(x+S)≤(N+1)*((x*x)+Q)
    grind

theorem sum_filter_as_ite (L : List α) (t : α→Bool) (f : α→Rat) :
    ((L.filter t).map f).sum=(L.map fun a => if t a then f a else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.filter_cons]
    cases h : t a <;> simp [h,ih,Rat.zero_add]

/-- Formally charge probability-weighted squared read widths to the
underlying local incidences. Each coin touches at most B sites, each site
is touched by total probability at most R, and its charge is at most M. -/
theorem weighted_incidence_variance (C : List α) (V : List β)
    (p : α→Rat) (w : β→Rat) (I : α→β→Bool)
    (B : Nat) (R M : Rat) (R0 : 0≤R)
    (p0 : ∀ c∈C, 0≤p c)
    (wBounds : ∀ v∈V, 0≤w v ∧ w v≤M)
    (rank : ∀ c∈C, (V.filter (I c)).length≤B)
    (rate : ∀ v∈V, ((C.filter (fun c => I c v)).map p).sum≤R) :
    (C.map fun c => p c*((V.filter (I c)).map w).sum*((V.filter (I c)).map w).sum).sum ≤
      (B:Rat)*R*M*(V.map w).sum := by
  let pay c v := if I c v then p c*(w v*w v) else 0
  let squared v := w v*w v
  have sq0 v (hv : v∈V) : 0≤squared v := Rat.mul_nonneg (wBounds v hv).1 (wBounds v hv).1
  have single c (hc : c∈C) :
      p c*((V.filter (I c)).map w).sum*((V.filter (I c)).map w).sum≤
        (B:Rat)*(V.map (pay c)).sum := by
    let T := V.filter (I c)
    have g := rat_cauchy T w
    let S := (T.map w).sum
    let Q := (T.map squared).sum
    have g' : S*S≤(T.length:Rat)*Q := g
    have q0 := sum_nonneg T squared (fun v hv => sq0 v (List.mem_filter.mp hv).1)
    have c' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (rank c hc)) q0
    have whole := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans g' c') (p0 c hc)
    have pay_eq : (V.map (pay c)).sum=p c*Q := by
      have e : V.map (pay c) = V.map (fun v => if I c v then p c*squared v else 0) := rfl
      rw [e,← sum_filter_as_ite,rat_sum_map_scale]
    rw [pay_eq]
    change p c*S*S≤(B:Rat)*(p c*Q)
    grind
  have main := rat_sum_map_le C _ _ single
  rw [rat_sum_map_scale,rat_sum_map_swap] at main
  have pair v (hv : v∈V) : (C.map fun c => pay c v).sum≤R*M*w v := by
    have ss := (wBounds v hv).1
    have second := Rat.mul_le_mul_of_nonneg_right (wBounds v hv).2 ss
    have eq : (C.map fun c => pay c v).sum =
      squared v*((C.filter fun c => I c v).map p).sum := by
      have ee : (fun c => pay c v)=(fun c => if I c v then squared v*p c else 0) := by
        funext c
        simp only [pay,squared]
        grind
      rw [ee,← sum_filter_as_ite,rat_sum_map_scale]
    rw [eq]
    have aa := Rat.mul_le_mul_of_nonneg_left (rate v hv) (sq0 v hv)
    have aa' := Rat.mul_le_mul_of_nonneg_right second R0
    unfold squared at aa
    grind
  have bound := rat_sum_map_le V _ _ pair
  rw [rat_sum_map_scale] at bound
  have total := Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a := B))
  change _≤(B:Rat)*(V.map (fun v => (C.map fun c => pay c v).sum)).sum at main
  grind

end BHPT.Nibble
