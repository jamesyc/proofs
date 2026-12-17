module
public import BHPT.AtomInnerColorProduct
public import BHPT.AtomColorForecastError
public import BHPT.BinaryExposureControls

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat} {β : Type}

theorem pair_widen {R : α→α→Prop} {d e : Nat} {a b : α×α} (h : d≤e) :
    PairWithin R d a b→PairWithin R e a b :=
  fun p => p.elim (fun q => .inl ⟨radius_widen h q.1,radius_widen h q.2⟩)
    (fun q => .inr ⟨radius_widen h q.1,radius_widen h q.2⟩)

private theorem unit_prod (L : List β) (f : β→Rat) (b : ∀ x∈L,0≤f x ∧ f x≤1) :
    0≤(L.map f).prod ∧ (L.map f).prod≤1 := by
  induction L with
  | nil => change (0:Rat)≤1 ∧ (1:Rat)≤1; exact ⟨by decide,Rat.le_refl⟩
  | cons x L ih =>
    have xB := b x (by simp)
    have h := ih (fun y hy => b y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.prod_cons]
    have p := TerminalMoments.rat_mul_le_pair xB.2 h.2 h.1 (show (0:Rat)≤1 by decide)
    rw [Rat.one_mul] at p
    exact ⟨Rat.mul_nonneg xB.1 h.1,p⟩

/-- Telescoping only over the tags that are used in this term. -/
theorem unit_products_error (L : List β) (f g : β→Rat) (e : Rat)
    (fB : ∀ x∈L,0≤f x ∧ f x≤1) (gB : ∀ x∈L,0≤g x ∧ g x≤1)
    (err : ∀ x∈L,Box (f x-g x) e) :
    Box ((L.map f).prod-(L.map g).prod) ((L.length:Rat)*e) := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil,List.length_nil,Rat.natCast_ofNat,Rat.zero_mul,Rat.sub_self]
           exact ⟨by grind,Rat.le_refl⟩
  | cons x L ih =>
    have xF := fB x (by simp)
    have xG := gB x (by simp)
    have Lf := unit_prod L f (fun y hy => fB y (List.mem_cons_of_mem _ hy))
    let P := (L.map f).prod
    let Q := (L.map g).prod
    have PB : Box P 1 := ⟨by have h := Lf.1; change 0≤P at h; grind,Lf.2⟩
    have GB : Box (g x) 1 := ⟨by grind,xG.2⟩
    have residual := ih (fun y hy => fB y (List.mem_cons_of_mem _ hy))
      (fun y hy => gB y (List.mem_cons_of_mem _ hy))
      (fun y hy => err y (List.mem_cons_of_mem _ hy))
    have d := ((err x (by simp)).mul PB).add (GB.mul residual)
    simp only [Rat.mul_one,Rat.one_mul] at d
    simp only [List.map_cons,List.prod_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    have eq : f x*P-g x*Q=(f x-g x)*P+g x*(P-Q) := by grind
    have p : (((L.length:Rat)+1)*e)=e+(L.length:Rat)*e := by grind
    change Box (f x*P-g x*Q) (((L.length:Rat)+1)*e)
    rwa [eq,p]

theorem outer_forecast_marginal (B : NativeBank v g) (n : Nat)
    (U : List (NativePort v g)) (nd : U.Nodup) (p : Rat)
    (u : NativePort v g) (mem : u∈U) (S : ColorStock c) (a : Fin c)
    (prot : S.protMass=1-p) :
    expectation (fun _ => p) U (nativeColorForecast B n u S a)=
      S.achieved (1-expectation (fun _ => p) U (B.forecast n (fun f => decide (touch u f)))) a := by
  have pc : expectation (fun _ => p) U (fun w => indicator (!(w u)))=S.protMass := by
    simp only [indicator_complement,expectation_sub,exp_const,coin_address_mean U _ nd u mem,prot]
  unfold nativeColorForecast
  rw [exp_add,exp_scale,exp_scale,expectation_sub,pc,expectation_sub,exp_const]
  unfold ColorStock.achieved ColorStock.prepaid
  by_cases h : a=S.terminal <;> simp [h,indicator,Rat.mul_comm]

noncomputable def nativeColorJoint (B : NativeBank v g) (n d : Nat) (s : Rat)
    (U : List (NativePort v g)) (p : NativePort v g→Rat)
    (S : NativePort v g→ColorStock c) (R : List (NativePort v g×Fin c)) : Rat :=
  expectation p U (fun keep =>
    expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
      (productValue (R.map (fun u => B.fiberColorRead n d keep u.1 (S u.1) u.2))))

/-- The actual conditional-matching and outer-protection products
are joined in the right order. The real shared law tracks the
product of individual forecast means with additive |R| times the
uniform fractional rounding loss. -/
theorem native_joint_forecast_error (B : NativeBank v g) (home : Fin g→Fin v→Prop)
    (names : B.named home) (n d : Nat) (s lo e : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo) (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1)))
    (e0 : 0≤e) (gain : 1-e≤((2^n:Nat):Rat)*lo^n)
    (U : List (NativePort v g)) (nd : U.Nodup) (p : NativePort v g→Rat)
    (pB : ∀ a∈U,0≤p a ∧ p a≤1) (S : NativePort v g→ColorStock c)
    (R : List (NativePort v g×Fin c)) (covered : ∀ r∈R,nativeForecastNeighborhood B r.1⊆U)
    (n0 : 0<n)
    (far : R.Pairwise fun u w => ¬PairWithin (hubIncidence home) (4*(n*(d+1))+2)
      (atomPair (literalPort u.1)) (atomPair (literalPort w.1))) :
    Box (nativeColorJoint B n d s U p S R-
      (R.map (fun u => expectation p U (nativeColorForecast B n u.1 (S u.1) u.2))).prod)
      ((R.length:Rat)*e) := by
  let f keep := (R.map (fun u => B.conditionalColor n d s keep u.1 (S u.1) u.2)).prod
  let g' keep := (R.map (fun u => nativeColorForecast B n u.1 (S u.1) u.2 keep)).prod
  have eq : nativeColorJoint B n d s U p S R=expectation p U f := by
    unfold nativeColorJoint
    exact congrArg (expectation p U) (funext (fun keep => inner_native_color_product B home names n d s keep S R far))
  have sep : R.Pairwise fun u w => ¬PairWithin (hubIncidence home) 4
      (atomPair (literalPort u.1)) (atomPair (literalPort w.1)) :=
    far.imp (fun {u w} h q => h (pair_widen (by
      have t : 0<n*(d+1) := Nat.mul_pos n0 (Nat.succ_pos d)
      omega) q))
  have outer := outer_native_color_product B home names n U nd p S R covered sep
  have avg : expectation p U g' =
      (R.map (fun u => expectation p U (nativeColorForecast B n u.1 (S u.1) u.2))).prod := by
    unfold productValue nativeForecastTerm at outer
    simpa only [g',List.map_map,Function.comp_def] using outer
  rw [eq,←avg,←expectation_sub]
  have point (keep : NativePort v g→Bool) : Box (f keep-g' keep) ((R.length:Rat)*e) :=
    unit_products_error R _ _ e (fun u _ => conditional_color_in_unit B n d s s0 s1 u.1 (S u.1) u.2 keep)
      (fun u _ => native_forecast_unit B n u.1 (S u.1) u.2 keep)
      (fun u _ => native_color_forecast_error B n d s lo e s0 s1 lo0 lo1 e0 gain u.1 (S u.1) u.2 keep)
  constructor
  · have h := exp_mono p U pB (fun _ => -((R.length:Rat)*e)) _ (fun w => (point w).1)
    rwa [exp_const] at h
  · have h := exp_mono p U pB _ (fun _ => (R.length:Rat)*e) (fun w => (point w).2)
    rwa [exp_const] at h

end BHPT.AtomPrep.PinMerge
