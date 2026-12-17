module
public import BHPT.NibbleOverlap

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {α β : Type} [DecidableEq α]

def pairMass (E : List β) (I : α→β→Bool) (p : β→Rat) (x y : α) : Rat :=
  (E.map fun e => if x≠y ∧ I x e=true ∧ I y e=true then p e else 0).sum

omit [DecidableEq α] in
theorem rat_sum_map_add (L : List α) (f g : α→Rat) :
    (L.map fun x => f x+g x).sum=(L.map f).sum+(L.map g).sum := by
  induction L with
  | nil => exact (Rat.zero_add 0).symm
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih]; grind

omit [DecidableEq α] in
theorem rat_sum_map_scale (L : List α) (f : α→Rat) (c : Rat) :
    (L.map fun x => c*f x).sum=c*(L.map f).sum := by
  induction L with
  | nil => exact (Rat.mul_zero c).symm
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih,Rat.mul_add]

omit [DecidableEq α] in
theorem rat_sum_map_swap (L : List α) (M : List β) (f : α→β→Rat) :
    (L.map (fun u => (M.map fun w => f u w).sum)).sum =
      (M.map (fun w => (L.map fun u => f u w).sum)).sum := by
  induction L with
  | nil =>
    change 0=(M.map fun _ => (0:Rat)).sum
    rw [rat_sum_const,Rat.mul_zero]
  | cons u L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (rat_sum_map_add M _ _).symm

omit [DecidableEq α] in
theorem sum_nonneg (L : List α) (f : α→Rat) (h : ∀ x∈L, 0≤f x) : 0≤(L.map f).sum := by
  induction L with
  | nil => exact Rat.le_refl
  | cons x L ih => exact Rat.add_nonneg (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))

omit [DecidableEq α] in
theorem one_mem_le_sum (L : List α) (f : α→Rat) (h : ∀ x∈L, 0≤f x) {a : α} (ha : a∈L) :
    f a≤(L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    have non := h x (by simp)
    have rest : ∀ t∈L, 0≤f t := fun t ht => h t (by simp [ht])
    rcases List.mem_cons.mp ha with rfl|hx
    · have sr := sum_nonneg L f rest
      change f a≤f a+(L.map f).sum
      grind
    · have h' := ih rest hx
      change f a≤f x+(L.map f).sum
      grind

omit [DecidableEq α] in
theorem two_incident (U : List α) (nd : U.Nodup) (f : α→Bool)
    (h : 2≤count U f) : ∃ x∈U, ∃ y∈U, x≠y ∧ f x=true ∧ f y=true := by
  let L := U.filter f
  have hn := nd.filter f
  change 2≤L.length at h
  cases eq : L with
  | nil => rw [eq] at h; contradiction
  | cons x A =>
    cases A with
    | nil => rw [eq] at h; contradiction
    | cons y A =>
      have x' : x∈L := by rw [eq]; simp
      have y' : y∈L := by rw [eq]; simp
      change L.Nodup at hn
      rw [eq] at hn
      have emp : y∈y::A := List.mem_cons_self ..
      have ne : x≠y := fun e => (List.nodup_cons.mp hn).1 (e.symm ▸ emp)
      exact ⟨x,(List.mem_filter.mp x').1,y,(List.mem_filter.mp y').1,ne,
        (List.mem_filter.mp x').2,(List.mem_filter.mp y').2⟩

/-- Every repeated mark address can be charged to a distinct pair of
observed hosts. A coarse rank-cubic allowance suffices for fixed size U. -/
theorem repeated_pair_bound (U : List α) (E : List β) (I : α→β→Bool) (p : β→Rat)
    (nd : U.Nodup) (b : Rat) (b0 : 0≤b) (mark0 : ∀ e∈E,0≤p e)
    (pairs : ∀ x∈U,∀ y∈U,x≠y → pairMass E I p x y≤b) :
    (E.map fun e => ((incidences U I e-1:Nat):Rat)*p e).sum ≤
      (U.length:Rat)*(U.length:Rat)*(U.length:Rat)*b := by
  let test (x y : α) (e : β) := if x≠y ∧ I x e=true ∧ I y e=true then p e else 0
  let score e := (U.map fun x => (U.map fun y => test x y e).sum).sum
  let K := (U.length:Rat)
  have point (e : β) (he : e∈E) :
      ((incidences U I e-1:Nat):Rat)*p e≤K*score e := by
    have non x y : 0≤test x y e := by
      dsimp [test]
      split
      · exact mark0 e he
      · exact Rat.le_refl
    have row x : 0≤(U.map fun y => test x y e).sum := sum_nonneg U _ (fun y _ => non x y)
    have full : 0≤score e := sum_nonneg U _ (fun x _ => row x)
    by_cases many : 2≤incidences U I e
    · obtain ⟨x,hX,y,hY,ne,hx,hy⟩ := two_incident U nd (fun z => I z e) many
      have first := one_mem_le_sum U (fun z => test x z e) (fun z _ => non x z) hY
      have second := one_mem_le_sum U (fun z => (U.map fun t => test z t e).sum) (fun z _ => row z) hX
      have special : test x y e=p e := by simp [test,ne,hx,hy]
      have le : p e≤score e := by rw [special] at first; exact Rat.le_trans first second
      have m : incidences U I e-1≤U.length :=
        Nat.le_trans (Nat.sub_le ..) (List.length_filter_le ..)
      have cap := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m) (mark0 e he)
      exact Rat.le_trans cap (Rat.mul_le_mul_of_nonneg_left le Rat.natCast_nonneg)
    · have no : incidences U I e-1=0 := by omega
      rw [no]
      simp only [Rat.natCast_ofNat,Rat.zero_mul]
      exact Rat.mul_nonneg Rat.natCast_nonneg full
  have upper := rat_sum_map_le E _ _ point
  rw [rat_sum_map_scale] at upper
  have e : (E.map score).sum = (U.map fun x => (U.map fun y => pairMass E I p x y).sum).sum := by
    dsimp [score,pairMass]
    rw [rat_sum_map_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact rat_sum_map_swap E U (fun e y => test x y e)
  rw [e] at upper
  have row (x : α) (hx : x∈U) : (U.map fun y => pairMass E I p x y).sum≤K*b := by
    have h := rat_sum_map_le U (pairMass E I p x) (fun _ => b) (fun y hy => by
      by_cases ne : x≠y
      · exact pairs x hx y hy ne
      · have eq : x=y := Classical.byContradiction ne
        subst y
        have z : pairMass E I p x x=0 := by simp [pairMass,rat_sum_const]
        rw [z]
        exact b0)
    rwa [rat_sum_const] at h
  have total := rat_sum_map_le U (fun x => (U.map fun y => pairMass E I p x y).sum) (fun _ => K*b) row
  rw [rat_sum_const] at total
  exact Rat.le_trans upper (by
    have h := Rat.mul_le_mul_of_nonneg_left total (Rat.natCast_nonneg (a := U.length))
    change K*(U.map fun x => (U.map fun y => pairMass E I p x y).sum).sum ≤ _
    dsimp [K] at *
    grind)

end BHPT.Nibble
