module
public import BHPT.PathCaseMatchingVariance
public import BHPT.NibbleDyadicWatch

@[expose] public section

/-! Bounded differences for the actual finite sampling without
replacement. Conditional branch widths use the true suffix coupling. -/
namespace BHPT.PathCase.Relabel
open AtomPrep.PinSample Coins Nibble BHPT.SmallCore RatBounds Martingale
variable {α : Type} [DecidableEq α]

def meanTrace (A : List α) : Nat → (List α → Rat) → List Rat
  | 0, f => [f []]
  | n+1, f => takeMean A (n+1) f ::
      A.flatMap (fun x => meanTrace (A.erase x) n (fun W => f (x::W)))

theorem trace_mean (A : List α) (n : Nat) (f : List α→Rat) :
    takeMean A n f ∈ meanTrace A n f := by cases n <;> simp [meanTrace,takeMean]

theorem trace_child (A : List α) (n : Nat) (f : List α→Rat) {x : α} (hx : x∈A) :
    meanTrace (A.erase x) n (fun W => f (x::W)) ⊆ meanTrace A (n+1) f := by
  intro y hy
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hx,hy⟩)

theorem trace_value (A : List α) (n : Nat) (f : List α→Rat)
    (nd : A.Nodup) {W : List α} (len : W.length=n) (wn : W.Nodup) (sub : W⊆A) :
    f W∈meanTrace A n f := by
  induction n generalizing A W f with
  | zero => have e : W=[] := List.length_eq_zero_iff.mp len; subst W; simp [meanTrace]
  | succ n ih =>
    cases W with
    | nil => simp at len
    | cons x W =>
      have hx := sub (by simp : x∈x::W)
      obtain ⟨notin,ndW⟩ := List.nodup_cons.mp wn
      have s : W⊆A.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun (e : y=x) => notin (e ▸ hy))).mpr (sub (List.mem_cons_of_mem _ hy))
      exact trace_child A n f hx (ih (A.erase x) (fun Y => f (x::Y)) (nd.erase _)
        (by simpa only [List.length_cons,Nat.succ.injEq] using len) ndW s)

omit [DecidableEq α] in
private theorem normalized_constant (A : List α) (a : 0<A.length) (c : Rat) :
    (A.length:Rat)⁻¹*(A.map (fun _ => c)).sum=c := by
  rw [rat_sum_const,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr a)),Rat.one_mul]

private theorem expense_replicate (c n : Nat) (s : Rat) :
    expense s (List.replicate n c) = (1+cap s c)^n := by
  induction n with
  | zero => simp [expense]
  | succ n ih =>
    rw [List.replicate_succ,Rat.pow_succ,←ih]
    exact Rat.mul_comm ..

private theorem unscale_center (x y d : Rat) (k c : Nat)
    (kx : (cut k x:Rat)=(k:Rat)*x)
    (ky : (cut k y:Rat)=(k:Rat)*y)
    (kc : (c:Rat)=(k:Rat)*d) (e : Close x y d) :
    (cut k x-cut k y).natAbs≤c := by
  have h := Rat.mul_le_mul_of_nonneg_left e.1 (Rat.natCast_nonneg (a:=k))
  have j := Rat.mul_le_mul_of_nonneg_left e.2 (Rat.natCast_nonneg (a:=k))
  have lo : -(c:Int) ≤ cut k x - cut k y := by
    apply Rat.intCast_le_intCast.mp
    simp only [Rat.intCast_neg,Rat.intCast_natCast,Rat.intCast_sub,kx,ky,kc]
    grind only
  have up : cut k x - cut k y ≤ (c:Int) := by
    apply Rat.intCast_le_intCast.mp
    simp only [Rat.intCast_natCast,Rat.intCast_sub,kx,ky,kc]
    grind only
  omega

private theorem permutation_mgf (A : List α) (n : Nat) (f : List α→Rat)
    (d s : Rat) (k c : Nat)
    (nd : A.Nodup) (fit : n≤A.length) (w : Width A n f d)
    (cl : Cleared (meanTrace A n f) k)
    (kc : (c:Rat)=(k:Rat)*d) (s0 : 0≤s) (small : (c:Rat)*s≤1/2) :
    takeMean A n (fun W => (1+s)^(cut k (f W)-cut k (takeMean A n f))) ≤
      (1+cap s c)^n := by
  induction n generalizing A f with
  | zero => simp [takeMean,Int.sub_self]
  | succ n ih =>
    have az : 0<A.length := by omega
    have m0 : 0<(A.length:Rat) := Rat.natCast_pos.mpr az
    have q0 : 0<1+s := by grind only
    let μ := takeMean A (n+1) f
    let μx := nextMean A [] n f
    let C := (1+cap s c)^n
    let jump (x : α) := cut k (μx x)-cut k μ
    have C0 : 0≤C := Rat.pow_nonneg (by have h:=cap_nonneg s c s0; grind only)
    have clμ : (cut k μ:Rat)=(k:Rat)*μ := cl _ (trace_mean A (n+1) f)
    have clx (x : α) (hx : x∈A) : (cut k (μx x):Rat)=(k:Rat)*(μx x) :=
      cl _ (trace_child A n f hx (trace_mean (A.erase x) n (fun W => f (x::W))))
    have each (x : α) (hx : x∈A) :
        takeMean (A.erase x) n (fun W => (1+s)^(cut k (f (x::W))-cut k μ)) ≤
          (1+(jump x:Rat)*s+cap s c)*C := by
      have cl' : Cleared (meanTrace (A.erase x) n (fun W => f (x::W))) k :=
        fun z hz => cl z (trace_child A n f hx hz)
      have hi := ih (A.erase x) (fun W => f (x::W)) (nd.erase _)
        (by rw [List.length_erase_of_mem hx];omega) (child_width nd w hx) cl'
      have g : (fun W => (1+s)^(cut k (f (x::W))-cut k μ)) =
          fun W => (1+s)^(jump x)*(1+s)^(cut k (f (x::W))-cut k (μx x)) := by
        funext W
        rw [←Rat.zpow_add (Rat.ne_of_gt q0)]
        congr 1
        unfold jump
        omega
      rw [g,uniform_scale]
      have b := unscale_center (μx x) μ d k c (clx x hx) clμ (kc) (branches_close nd fit w hx)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt (Rat.zpow_pos q0)))
        (Rat.mul_le_mul_of_nonneg_right (int_power_upper _ _ s0 b small) C0)
    have sumJ : (A.map (fun x => (jump x:Rat))).sum=0 := by
      have p : (A.map (fun x => (jump x:Rat))).sum =
          (A.map (fun x => (k:Rat)*(μx x-μ))).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        dsimp only [jump]
        rw [Rat.intCast_sub,clx x hx,clμ]
        grind only
      rw [p,rat_sum_map_scale,rat_sum_map_sub,rat_sum_const]
      have r : (A.map μx).sum = (A.length:Rat)*μ := by
        have e : μ=(A.length:Rat)⁻¹*(A.map μx).sum := prefix_round A n f (List.ne_nil_of_length_pos az)
        rw [e,←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt m0),Rat.one_mul]
      rw [r,Rat.sub_self,Rat.mul_zero]
    rw [prefix_round _ _ _ (List.ne_nil_of_length_pos az)]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (rat_sum_map_le A _ _ each)
      (Rat.le_of_lt (Rat.inv_pos.mpr m0)))
    have e : (A.map (fun x => (1+(jump x:Rat)*s+cap s c)*C)).sum =
        ((A.map (fun _ => 1+cap s c)).sum+(A.map (fun x => (jump x:Rat)*s)).sum)*C := by
      have h : (fun x => (1+(jump x:Rat)*s+cap s c)*C) =
          fun x => C*((1+cap s c)+(jump x:Rat)*s) := funext fun _ => by grind only
      rw [h,rat_sum_map_scale,rat_sum_map_add,Rat.mul_comm C]
    rw [e,show (fun x => (jump x:Rat)*s) = (fun x => s*(jump x:Rat)) from funext fun _ => Rat.mul_comm ..,
      rat_sum_map_scale,sumJ,Rat.mul_zero,Rat.add_zero,←Rat.mul_assoc,normalized_constant A az,Rat.pow_succ]
    rw [Rat.mul_comm]; exact Rat.le_refl


private theorem power_product {q : Rat} (ne : q≠0) (u r : Nat) :
    q^(u*r)=(q^u)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add ne,
      Rat.zpow_natCast,Rat.zpow_natCast,ih,Rat.pow_succ]

private theorem power_base {a b : Rat} (a0 : 0≤a) (le : a≤b) (n : Nat) :
    a^n≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a0)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans a0 le)))

/-- The existing dyadic scale now also applies to the actual
without-replacement experiment (one signed upper tail). -/
theorem uniform_upper_loss (A : List α) (n : Nat) (f : List α→Rat) (d : Rat)
    (nd : A.Nodup) (fit : n≤A.length) (w : Width A n f d) (d0 : 0≤d)
    (q : TailScale) (jump : q.scale*d≤1/2)
    (var : 2*(q.scale*d)*(q.scale*d)*(n:Rat)≤1/2) :
    takeMean A n (fun W => indicator (decide (q.error≤f W-takeMean A n f)))≤q.loss := by
  let a := q.error/(q.order:Rat)
  let μ := takeMean A n f
  have r0 : 0<(q.order:Rat) := Rat.natCast_pos.mpr q.order0
  have a0 : 0≤a := Rat.mul_nonneg q.error0 (Rat.le_of_lt (Rat.inv_pos.mpr r0))
  have ar : a*(q.order:Rat)=q.error := Rat.div_mul_cancel (Rat.ne_of_gt r0)
  obtain ⟨k,k0,clear⟩ := finite_clear (d::q.error::a::meanTrace A n f)
  have kp : 0<(k:Rat) := Rat.natCast_pos.mpr k0
  have tr : Cleared (meanTrace A n f) k := fun v hv => clear v (by simp [hv])
  have cd : (cut k d:Rat)=(k:Rat)*d := clear d (by simp)
  have ce : (cut k q.error:Rat)=(k:Rat)*q.error := clear q.error (by simp)
  have ca : (cut k a:Rat)=(k:Rat)*a := clear a (by simp)
  have cm : (cut k μ:Rat)=(k:Rat)*μ := tr _ (trace_mean A n f)
  let s := q.scale/(k:Rat)
  have s0 : 0≤s := Rat.mul_nonneg q.scale0 (Rat.le_of_lt (Rat.inv_pos.mpr kp))
  have sk : s*(k:Rat)=q.scale := Rat.div_mul_cancel (Rat.ne_of_gt kp)
  have cut_nonneg (x : Rat) (x0 : 0≤x) (c : (cut k x:Rat)=(k:Rat)*x) :
      ((cut k x).toNat:Rat)=(k:Rat)*x := by
    have e : 0≤(cut k x:Rat) := c ▸ Rat.mul_nonneg (Rat.le_of_lt kp) x0
    have int : 0≤cut k x := Rat.intCast_nonneg.mp e
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg int,c]
  let c := (cut k d).toNat
  have kc : (c:Rat)=(k:Rat)*d := cut_nonneg _ d0 cd
  have cs : (c:Rat)*s=q.scale*d := by rw [kc]; grind only
  have small : (c:Rat)*s≤1/2 := by rwa [cs]
  have vs : varianceBudget s (List.replicate n c)≤1/2 := by
    unfold varianceBudget
    have e : (List.replicate n c).map (cap s) = (List.replicate n c).map (fun _ => cap s c) := by
      simp only [List.map_replicate]
    rw [e,rat_sum_const,List.length_replicate,cap,cs]
    simpa only [Rat.mul_comm (n:Rat)] using var
  have mgf := permutation_mgf A n f d s k c nd fit w tr kc s0 small
  have exp := expense_le_two s (List.replicate n c) s0 vs
  rw [expense_replicate] at exp
  have h := Rat.le_trans mgf exp
  let B := fun W => indicator (decide (q.error≤f W-μ))
  have mk : (1+s)^cut k q.error*takeMean A n B≤2 := by
    rw [←uniform_scale]
    apply Rat.le_trans (uniform_mono nd fit ?_) h
    intro W len wn sub
    by_cases e : q.error≤f W-μ
    · have cv : (cut k (f W):Rat)=(k:Rat)*f W := tr _ (trace_value A n f nd len wn sub)
      have since : cut k q.error≤cut k (f W)-cut k μ := by
        apply Rat.intCast_le_intCast.mp
        rw [Rat.intCast_sub,ce,cv,cm]
        have t := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt kp)
        grind only
      simpa only [B,e,decide_true,indicator,ite_true,Rat.mul_one] using int_power_mono s s0 since
    · have zero : B W=0 := by simp [B,indicator,e]
      rw [zero,Rat.mul_zero]
      exact Rat.le_of_lt (Rat.zpow_pos (by grind only : 0<1+s))
  let j := (cut k a).toNat
  have cj : (j:Rat)=(k:Rat)*a := cut_nonneg _ a0 ca
  have js : (j:Rat)*s=q.scale*a := by rw [cj]; grind only
  have je : cut k q.error=((j*q.order:Nat):Int) := by
    apply Rat.intCast_inj.mp
    rw [ce,Rat.intCast_natCast,Rat.natCast_mul,cj]
    grind only
  have lower := power_lower j s0
  rw [js] at lower
  have g : 0≤1+q.scale*a := by have e := Rat.mul_nonneg q.scale0 a0; grind only
  have cost : 0<q.cost := Rat.pow_pos (by have e:=Rat.mul_nonneg q.scale0 a0; exact by grind only)
  have grow := power_base g lower q.order
  rw [je,Rat.zpow_natCast,power_product (by grind only : (1+s:Rat)≠0)] at mk
  have nn : 0≤takeMean A n B := by
    rw [←uniform_const A n 0]
    apply uniform_mono nd fit
    intro W _ _ _
    by_cases e : q.error≤f W-μ <;> simp [indicator,B,e] <;> decide
  have hPaid := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right grow nn) mk
  change q.cost*takeMean A n B≤2 at hPaid
  have exact' : q.loss*q.cost=2 := Rat.div_mul_cancel (Rat.ne_of_gt cost)
  have gPaid : takeMean A n B*q.cost≤2 := by rw [Rat.mul_comm]; exact hPaid
  rw [←exact'] at gPaid
  exact Rat.le_of_mul_le_mul_right gPaid cost


private theorem uniform_neg (A : List α) (n : Nat) (f : List α→Rat) :
    takeMean A n (fun W => -f W) = -takeMean A n f := by
  have e : (fun W => -f W) = fun W => (-1:Rat)*f W := funext fun _ => by grind only
  rw [e,uniform_scale]
  grind only

private theorem negative_width {A : List α} {n : Nat} {f : List α→Rat} {d : Rat}
    (w : Width A n f d) : Width A n (fun W => -f W) d := by
  intro W len nd sub u hu v hv
  have e := w W len nd sub u hu v hv
  exact ⟨by have h:=e.2; grind only,by have h:=e.1; grind only⟩

private theorem sum_hit {ι : Type} (T : List ι) (f : ι→Rat) (nn : ∀ i∈T,0≤f i)
    {i : ι} (hi : i∈T) : f i≤(T.map f).sum := by
  induction T with
  | nil => cases hi
  | cons v T ih =>
    simp only [List.map_cons,List.sum_cons]
    have y := nn v (by simp)
    have n : ∀ i∈T,0≤f i := fun i h => nn i (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hi with rfl|e
    · have e := sum_nonneg T f n
      grind only
    · have x := ih n e
      grind only

/-- One realizable ordered prefix pays a polynomial-sized catalogue with
a shared dyadic budget. No exchange of a support point between tests. -/
theorem choose_uniform_at_scale {ι : Type} (A : List α) (n N K : Nat)
    (nd : A.Nodup) (fit : n≤A.length) (N2 : 2≤N) (z : Rat) (z0 : 0<z)
    (T : List ι) (many : T.length≤N^K) (F : ι → List α→Rat) (d : Rat) (d0 : 0≤d)
    (jump : (dyadicScale N K z z0).scale*d≤1/2)
    (var : let lam := (dyadicScale N K z z0).scale; 2*(lam*d)*(lam*d)*(n:Rat)≤1/2)
    (width : ∀ t∈T,Width A n (F t) d) :
    ∃ W : List α, W.length=n ∧ W.Nodup ∧ W⊆A ∧
      ∀ t∈T, -z < F t W-takeMean A n (F t) ∧ F t W-takeMean A n (F t)<z := by
  let Bplus (t : ι) (W : List α) := indicator (decide (z≤F t W-takeMean A n (F t)))
  let Bminus (t : ι) (W : List α) := indicator (decide (z≤takeMean A n (F t)-F t W))
  let score' (W : List α) := (T.map (fun t => Bplus t W + Bminus t W)).sum
  let q := dyadicScale N K z z0
  have loss (t : ι) (ht : t∈T) :
      takeMean A n (fun W => Bplus t W+Bminus t W) ≤dyadicLoss N K+dyadicLoss N K := by
    rw [uniform_add]
    apply rat_add_le
    · exact Rat.le_trans (uniform_upper_loss A n (F t) d nd fit (width t ht) d0 q jump var)
        (dyadic_loss_ok N K z z0)
    · have h := uniform_upper_loss A n (fun W => -F t W) d nd fit
        (negative_width (width t ht)) d0 q jump var
      rw [uniform_neg] at h
      have e : (fun W => indicator (decide (q.error≤-F t W- -takeMean A n (F t)))) = Bminus t := by
        funext W
        have e : -F t W - -takeMean A n (F t) = takeMean A n (F t) - F t W := by grind only
        rw [e]
        rfl
      rw [e] at h
      exact Rat.le_trans h (dyadic_loss_ok N K z z0)
  have total : takeMean A n score'<1 := by
    unfold score'
    rw [uniform_sum]
    have a := rat_sum_map_le T _ _ loss
    rw [rat_sum_const] at a
    have u := dyadic_union_budget N K T.length N2 many
    grind only
  apply Classical.byContradiction
  intro bad
  have pay (W : List α) (len : W.length=n) (wn : W.Nodup) (sub : W⊆A) : 1≤score' W := by
    have h : ¬∀ t∈T, -z < F t W-takeMean A n (F t) ∧ F t W-takeMean A n (F t)<z :=
      fun ok => bad ⟨W,len,wn,sub,ok⟩
    obtain ⟨t,fail⟩ := Classical.not_forall.mp h
    have ht : t∈T := Classical.byContradiction fun hn => fail (fun hh => False.elim (hn hh))
    have f' := Classical.not_and_iff_not_or_not.mp (fun yes => fail (fun _ => yes))
    have fail : F t W-takeMean A n (F t) ≤ -z ∨ z ≤ F t W-takeMean A n (F t) :=
      f'.elim (fun h => .inl (Rat.not_lt.mp h)) (fun h => .inr (Rat.not_lt.mp h))
    have nn (a : Rat) : 0≤indicator (decide (z≤a)) := by
      by_cases h : z≤a <;> simp [indicator,h] <;> decide
    have tail (t : ι) : 0≤Bplus t W ∧ 0≤Bminus t W := ⟨nn _,nn _⟩
    have cap := sum_hit T (fun t => Bplus t W+Bminus t W)
      (fun u _ => Rat.add_nonneg (tail u).1 (tail u).2) ht
    have h1 : 1≤Bplus t W+Bminus t W := by
      rcases fail with h|h
      · have h' : z≤takeMean A n (F t)-F t W := by grind only
        have e : Bminus t W=1 := by simp [Bminus,indicator,h']
        rw [e]
        have n := (tail t).1
        grind only
      · have e : Bplus t W=1 := by simp [Bplus,indicator,h]
        rw [e]
        have n := (tail t).2
        grind only
    exact Rat.le_trans h1 cap
  have b := uniform_mono nd fit (f := fun _ => 1) (g := score') pay
  rw [uniform_const] at b
  exact (Rat.not_lt.mpr b) total

private theorem perm_from_draw {A W : List α} (nd : A.Nodup)
    (wn : W.Nodup) (len : W.length=A.length) (sub : W⊆A) : W.Perm A := by
  apply (List.perm_ext_iff_of_nodup wn nd).mpr
  intro a
  refine ⟨fun h => sub h,fun ha => ?_⟩
  apply Classical.byContradiction
  intro na
  have e : W⊆A.erase a := fun v hv => (List.mem_erase_of_ne (fun (e : v=a) => na (e ▸ hv))).mpr (sub hv)
  have l := wn.length_le_of_subset e
  rw [List.length_erase_of_mem ha] at l
  have k := List.length_pos_of_mem ha
  omega

/-- A single actual matching calibrates every fixed ordered pair of
physical post-B pools against the paper product baseline with exact overlap
subtraction. Tolerance is z times the number of active labels. -/
theorem choose_matching_products {ι : Type} (A : List α) (b K : Nat)
    (nd : A.Nodup) (len : A.length=2*b) (T : List ι) (many : T.length≤(2*b)^K)
    (p q : ι→α→Bool) (z : Rat) (z0 : 0<z) (big : rawCutoff K z 4≤2*b) :
    ∃ W : List α, W.Perm A ∧ ∀ t∈T,
      let f := matchingCenter b (fun x y => p t x && q t y);
      let μ := (b:Rat) * ((A.countP (p t):Rat)*(A.countP (q t):Rat) -
        (A.countP (fun x => p t x && q t x):Rat)) *
          ((A.length:Rat)⁻¹ * (((A.length-1:Nat):Rat)⁻¹));
      -(z*((2*b:Nat):Rat)) < f W-μ ∧ f W-μ<z*((2*b:Nat):Rat) := by
  let N := 2*b
  have ready := rawSizeReady K z 4 N big
  have N2 : 2≤N := by have l := Nat.log2_le_self N; have r := ready.1; omega
  have zN : 0<z*(N:Rat) := Rat.mul_pos z0 (Rat.natCast_pos.mpr (by omega))
  have expense := dyadic_linear_budget N K z 4 2 (N:Rat) z0 (by decide)
    ready.1 ready.2 (by decide) (by grind only)
  obtain ⟨W,l,wn,sub,ok⟩ := choose_uniform_at_scale A N N K nd (by omega) N2 (z*(N:Rat)) zN
    T many (fun t => matchingCenter b (fun x y => p t x && q t y)) 2 (by decide)
    expense.1 expense.2 (fun t _ => matching_center_width A b _)
  refine ⟨W,perm_from_draw nd wn (by omega) sub,?_⟩
  intro t ht
  have h := ok t ht
  rw [matching_product_mean A b nd len (p t) (q t)] at h
  exact h

end BHPT.PathCase.Relabel
