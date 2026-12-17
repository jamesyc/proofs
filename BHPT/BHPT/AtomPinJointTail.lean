module
public import BHPT.AtomPinJointNative
public import BHPT.AtomAnchorDyadicMoment

@[expose] public section

/-! For whole-hub injections, one fixed-host read depends on a
single complete hub word. The independent product pays the sum
of the actual conditional means across hubs, not individual
uniform bounds that would be false for a selected matching. -/
namespace BHPT.AtomPrep.PinSample

open Coins Nibble TerminalMoments FamilyAnchorState.NativeAnchorRun

private theorem power_add {q : Rat} (q0 : 0<q) (a b : Nat) :
    q^(a+b)=q^a*q^b := by
  rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt q0),Rat.zpow_natCast,Rat.zpow_natCast]

private theorem power_ge_one {q : Rat} (q1 : 1≤q) (b : Nat) : (1:Rat)≤q^b := by
  have q0 : 0≤q := by grind
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Rat.pow_succ]
    have r := Rat.mul_le_mul_of_nonneg_right ih q0
    rw [Rat.one_mul] at r
    exact Rat.le_trans q1 r

private theorem power_mono {q : Rat} (q1 : 1≤q) {a b : Nat} (ab : a≤b) :
    q^a≤q^b := by
  have q0 : 0<q := by grind
  have r := Rat.mul_le_mul_of_nonneg_left (power_ge_one q1 (b-a))
    (Rat.pow_nonneg (Rat.le_of_lt q0) : 0≤q^a)
  rwa [Rat.mul_one,←power_add q0,show a+(b-a)=b by omega] at r

private theorem power_scale {q : Rat} (q0 : 0<q) (a b : Nat) : q^(a*b)=(q^a)^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,power_add q0,ih,Rat.pow_succ]

private theorem power_compare {a b : Rat} (a0 : 0≤a) (ab : a≤b) (k : Nat) : a^k≤b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a0)
      (Rat.mul_le_mul_of_nonneg_left ab (Rat.pow_nonneg (Rat.le_trans a0 ab)))

private theorem prod_nonnegative {α : Type} (L : List α) (f : α→Rat)
    (nn : ∀ x∈L,0≤f x) : 0≤(L.map f).prod := by
  induction L with
  | nil => change (0:Rat)≤1; decide
  | cons e L ih =>
    exact Rat.mul_nonneg (nn e List.mem_cons_self) (ih (fun x h => nn x (List.mem_cons_of_mem _ h)))

private theorem prod_compare {α : Type} (L : List α) (f g : α→Rat)
    (nn : ∀ x∈L,0≤f x) (le : ∀ x∈L,f x≤g x) : (L.map f).prod≤(L.map g).prod := by
  induction L with
  | nil => exact Rat.le_refl
  | cons x L ih =>
    have q := ih (fun y h => nn y (List.mem_cons_of_mem _ h)) (fun y h => le y (List.mem_cons_of_mem _ h))
    have gt := Rat.le_trans (nn x List.mem_cons_self) (le x List.mem_cons_self)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (le x List.mem_cons_self)
      (prod_nonnegative L f (fun y m => nn y (List.mem_cons_of_mem _ m)))) (Rat.mul_le_mul_of_nonneg_left q gt)

private theorem prod_powers (q : Rat) (q0 : 0<q) (A : List Nat) :
    (A.map (fun d => q^d)).prod=q^A.sum := by
  induction A with
  | nil => simp only [List.map_nil,List.prod_nil,List.sum_nil,Rat.pow_zero]
  | cons k A ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,power_add q0]

/-- A fine rational grid pays the total drift, with less than
one spare whole dyadic block across all rows. -/
theorem product_budget (A : List Rat) (good : ∀ x∈A,0≤x) (d : Nat)
    (mass : 2*A.sum+1≤(d:Rat)) : (A.map (fun x => 1+x)).prod≤(2:Rat)^d := by
  let k := A.length+1
  let K := (k:Rat)
  let s := (2*K)⁻¹
  let Q := 1+s
  let steps (x : Rat) := natCeil (2*K*x)
  have K0 : 0<K := Rat.natCast_pos.mpr (by dsimp [k]; omega)
  have K1 : 1≤K := Rat.natCast_le_natCast.mpr (by dsimp [k]; omega)
  have d0 : 0<2*K := Rat.mul_pos (by decide) K0
  have e := Rat.mul_inv_cancel (2*K) (Rat.ne_of_gt d0)
  have s0 : 0<s := Rat.inv_pos.mpr d0
  have Q0 : 0<Q := by dsimp [Q]; grind
  have Q1 : 1≤Q := by dsimp [Q]; grind
  have ks : K*s=1/2 := by
    have f : 2*(K*s)=1 := by dsimp [s] at *; grind
    grind
  have before (x : Rat) (m : x∈A) : 1+x≤Q^(steps x) := by
    have h := (natCeil_between (2*K*x) (Rat.mul_nonneg (Rat.le_of_lt d0) (good x m))).1
    have l := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt s0)
    change 2*K*x*s≤(steps x:Rat)*s at l
    have v := unit_bernoulli s (Rat.le_of_lt s0) (steps x)
    have inv : (2*K)*s=1 := e
    have swing : 2*K*x*s=x := by
      calc
        _ = x*((2*K)*s) := by grind
        _ = x := by rw [inv,Rat.mul_one]
    rw [swing] at l
    exact Rat.le_trans (rat_add_le Rat.le_refl l) v
  have p := prod_compare A (fun x => 1+x) (fun x => Q^(steps x))
    (fun a ha => by have b := good a ha; grind) before
  have factor (a : Rat) (m : a∈A) : (steps a:Rat)≤2*K*a+1 :=
    Rat.le_of_lt (natCeil_between (2*K*a) (Rat.mul_nonneg (Rat.le_of_lt d0) (good a m))).2
  have off := rat_sum_map_le A (fun a => (steps a:Rat)) (fun a => 2*K*a+1) factor
  rw [rat_sum_map_add,rat_sum_map_scale,rat_sum_const,Rat.mul_one,List.map_id'] at off
  have cast (A : List Rat) : (↑((A.map steps).sum):Rat)=(A.map (fun a => (steps a:Rat))).sum := by
    induction A with
    | nil => rfl
    | cons a A ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
  have kn : (A.length:Rat)≤K := Rat.natCast_le_natCast.mpr (by dsimp [k]; omega)
  have comp := Rat.mul_le_mul_of_nonneg_left mass (Rat.le_of_lt K0)
  have castCap : (↑((A.map steps).sum):Rat)≤((k*d:Nat):Rat) := by
    rw [cast,Rat.natCast_mul]
    change _≤K*(d:Rat)
    apply Rat.le_trans off
    calc
      _ ≤ 2*K*A.sum+K := rat_add_le Rat.le_refl kn
      _ = K*(2*A.sum+1) := by rw [Rat.mul_add,Rat.mul_one]; grind
      _ ≤ _ := comp
  have final := Rat.natCast_le_natCast.mp castCap
  have prices : (A.map (fun x => Q^(steps x))).prod=Q^(A.map steps).sum := by
    simpa only [List.map_map,Function.comp_def] using prod_powers Q Q0 (A.map steps)
  have block : Q^k≤2 := Rat.le_trans (unit_quad_abs s (Rat.le_of_lt s0) k (by rw [ks]; exact Rat.le_refl)) (by grind)
  rw [prices] at p
  have ext := power_mono Q1 final
  rw [power_scale Q0] at ext
  exact Rat.le_trans p (Rat.le_trans ext (power_compare (Rat.pow_nonneg (Rat.le_of_lt Q0)) block d))

variable {α : Type} [DecidableEq α]

abbrev FibreScore (α : Type) := Fibre α×(List α→Nat)

def fibreSum (f : List (List α→Nat)) (L : List (List α)) : Nat :=
  match f,L with
  | ed::f,l::L => ed l+fibreSum f L
  | _,_ => 0

omit [DecidableEq α] in
theorem fibre_power (f : List (List α→Nat)) (L : List (List α)) {q : Rat} (q0 : 0<q) :
    q^(fibreSum f L)=fibreProduct (f.map (fun ed L => q^(ed L))) L := by
  induction f generalizing L with
  | nil => cases L <;> simp only [fibreSum,fibreProduct,List.map_nil,Rat.pow_zero]
  | cons ed f ih =>
    cases L with
    | nil => simp only [fibreSum,fibreProduct,List.map_cons,Rat.pow_zero]
    | cons l L => simp only [fibreSum,List.map_cons,fibreProduct,power_add q0,ih L]

def FibreScore.mean (S : FibreScore α) : Rat :=
  takeMean S.1.bank S.1.need (fun L => (S.2 L:Rat))

theorem FibreScore.power_bound (S : FibreScore α) (s : Rat) (s0 : 0≤s)
    (small : ∀ L,S.1.Legal L→(S.2 L:Rat)*s≤1/2) :
    takeMean S.1.bank S.1.need (fun L => (1+s)^(S.2 L))≤1+2*s*S.mean := by
  have q := uniform_mono S.1.distinct S.1.enough (f:=fun L => (1+s)^(S.2 L))
    (g:=fun L => 1+(2*s)*(S.2 L:Rat)) (fun L e n b => unit_quad_abs s s0 (S.2 L) (small L ⟨e,n,b⟩))
  rwa [uniform_add,uniform_const,uniform_scale] at q

theorem FibreScore.mean_nonneg (S : FibreScore α) : 0≤S.mean := by
  have q := uniform_mono S.1.distinct S.1.enough (f:=fun _ => 0)
    (g:=fun L => (S.2 L:Rat)) (fun _ _ _ _ => Rat.natCast_nonneg)
  rw [uniform_const] at q
  exact q

/-- Exact finite dyadic upper tail for the true joint injections. -/
theorem joint_dyadic_tail (S : List (FibreScore α)) (s : Rat) (s0 : 0≤s)
    (d low bits cap : Nat)
    (small : ∀ f∈S,∀ L,f.1.Legal L→(f.2 L:Rat)*s≤1/2)
    (ledger : 4*s*(S.map FibreScore.mean).sum+1≤(d:Rat))
    (rise : 1≤(low:Rat)*s) (target : low*(d+bits)≤cap) :
    (2:Rat)^bits*jointMean (S.map Prod.fst)
      (fun L => indicator (decide (cap≤fibreSum (S.map Prod.snd) L)))≤1 := by
  let q : Rat := 1+s
  let μ (f : FibreScore α) := 2*s*f.mean
  let B := S.map Prod.fst
  let trial (L : List (List α)) := indicator (decide (cap≤fibreSum (S.map Prod.snd) L))
  let bad := jointMean B trial
  have q0 : 0<q := by dsimp [q]; grind
  have q1 : 1≤q := by dsimp [q]; grind
  have bad0 : 0≤bad := by
    have r := joint_mono (B:=B) (f:=fun _ => 0) (g:=trial) (fun L _ => by unfold trial indicator; split <;> decide)
    simpa only [joint_const] using r
  have core := joint_mono (B:=B) (f:=fun L => q^cap*trial L)
    (g:=fun L => q^(fibreSum (S.map Prod.snd) L)) (fun L _ => by
      by_cases hit : cap≤fibreSum (S.map Prod.snd) L
      · simpa [trial,indicator,hit] using power_mono q1 hit
      · simpa [trial,indicator,hit] using (Rat.pow_nonneg (Rat.le_of_lt q0) :
          0≤q^(fibreSum (S.map Prod.snd) L)))
  rw [joint_scale] at core
  have proj : jointMean B (fun L => q^(fibreSum (S.map Prod.snd) L))=
      (S.map (fun f => takeMean f.1.bank f.1.need (fun L => q^(f.2 L)))).prod := by
    have r := joint_fibre_product (S.map (fun f => (f.1,(fun L => q^(f.2 L)))))
    simp only [List.map_map,Function.comp_def] at r
    rw [←r]
    apply congrArg (jointMean B)
    funext L
    simpa only [List.map_map,Function.comp_def] using fibre_power (S.map Prod.snd) L q0
  rw [proj] at core
  have le := prod_compare S (fun f => takeMean f.1.bank f.1.need (fun L => q^(f.2 L)))
      (fun f => 1+μ f)
      (fun f _ => by
        have b := uniform_mono f.1.distinct f.1.enough (f:=fun _ => 0)
          (g:=fun L => q^(f.2 L)) (fun L _ _ _ => Rat.pow_nonneg (Rat.le_of_lt q0))
        simpa only [uniform_const] using b)
      (fun f hf => f.power_bound s s0 (small f hf))
  have bounds : ∀ z∈S.map μ,0≤z := by
    intro z hz
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) f.mean_nonneg
  have total : 2*(S.map μ).sum+1≤(d:Rat) := by
    unfold μ
    rw [rat_sum_map_scale]
    grind
  have p := product_budget (S.map μ) bounds d total
  simp only [List.map_map,Function.comp_def] at p
  have el : (2:Rat)≤q^low := Rat.le_trans (by grind) (unit_bernoulli s s0 low)
  have ll : (2:Rat)^(d+bits)≤q^cap := Rat.le_trans (power_compare (by decide) el _)
    (by rw [←power_scale q0]; exact power_mono q1 target)
  have all : (2:Rat)^(d+bits)*bad≤(2:Rat)^d :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ll bad0) (Rat.le_trans core (Rat.le_trans le p))
  rw [power_add (by decide : (0:Rat)<2),Rat.mul_assoc] at all
  have positive : 0<(2:Rat)^d := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_left _ positive
  rwa [Rat.mul_one]

end BHPT.AtomPrep.PinSample
