module
public import BHPT.CoinDoob
public import BHPT.MartingaleVariance

@[expose] public section

namespace BHPT.Coins

open Martingale
variable {α : Type} [DecidableEq α]

private theorem convex_width (p a b c : Rat) (p0 : 0≤p) (p1 : p≤1)
    (ha : a≤b+c) (hb : b≤a+c) :
    (let m := (1-p)*a+p*b; -c≤a-m ∧ a-m≤c ∧ -c≤b-m ∧ b-m≤c) := by
  dsimp
  have c0 : 0≤c := by grind
  have p0' : 0≤1-p := by grind
  have p1' : 1-p≤1 := by grind
  have h1 : -c≤a-b := by grind
  have h2 : a-b≤c := by grind
  have h3 : -c≤b-a := by grind
  have h4 : b-a≤c := by grind
  have e1 := Rat.mul_le_mul_of_nonneg_left h1 p0
  have e2 := Rat.mul_le_mul_of_nonneg_left h2 p0
  have e3 := Rat.mul_le_mul_of_nonneg_left h3 p0'
  have e4 := Rat.mul_le_mul_of_nonneg_left h4 p0'
  have pc := Rat.mul_le_mul_of_nonneg_right p1 c0
  have qc := Rat.mul_le_mul_of_nonneg_right p1' c0
  exact ⟨by grind,by grind,by grind,by grind⟩

private theorem cast_bounds (z : Int) (c : Nat)
    (hl : -(c:Rat)≤(z:Rat)) (hr : (z:Rat)≤(c:Rat)) : z.natAbs≤c := by
  have il : -(c:Int)≤z := Rat.intCast_le_intCast.mp (by simpa only [Rat.intCast_neg,Rat.intCast_natCast] using hl)
  have ir : z≤(c:Int) := Rat.intCast_le_intCast.mp (by simpa only [Rat.intCast_natCast] using hr)
  cases z with
  | ofNat n => exact Int.ofNat_le.mp ir
  | negSucc n =>
    change n+1≤c
    change -(c:Int)≤-((n+1:Nat):Int) at il
    omega

theorem reveal_variance (p : α→Rat) (L : List α) (nd : L.Nodup)
    (f : (α→Bool)→Rat) (d : α→Rat) (c : α→Nat) (k : Nat)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1)
    (width : ∀ a∈L, HasWidth f a (d a))
    (caps : ∀ a∈L, (k:Rat)*d a≤(c a:Rat))
    (clear : Cleared (allMeans p L f) k) :
    (reveal p k L f).Variance (L.map fun a => (c a,p a*((c a:Rat)*(c a:Rat)))) := by
  induction L generalizing f with
  | nil => exact .stop
  | cons a L ih =>
    let f₀ := fun ω => f (put ω a false)
    let f₁ := fun ω => f (put ω a true)
    let m₀ := expectation p L f₀
    let m₁ := expectation p L f₁
    let m := expectation p (a::L) f
    have mRel : m=(1-p a)*m₀+p a*m₁ := rfl
    have hp := law a (by simp)
    have widthAt := width a (by simp)
    have cap := caps a (by simp)
    have nd' := (List.nodup_cons.mp nd).2
    have law' x hx := law x (List.mem_cons_of_mem a hx)
    have caps' x hx := caps x (List.mem_cons_of_mem a hx)
    have nd₀ : a∉L := (List.nodup_cons.mp nd).1
    have width' (b : Bool) (x : α) (hx : x∈L) : HasWidth (fun ω => f (put ω a b)) x (d x) :=
      width_restrict (fun h => nd₀ (by rwa [h] at hx)) (width x (List.mem_cons_of_mem a hx)) b
    have clear₀ : Cleared (allMeans p L f₀) k := fun x hx =>
      clear x (List.mem_cons_of_mem m (List.mem_append_left _ hx))
    have clear₁ : Cleared (allMeans p L f₁) k := fun x hx =>
      clear x (List.mem_cons_of_mem m (List.mem_append_right _ hx))
    have h := branch_width p L law' f a (d a) widthAt
    have hh := convex_width (p a) m₀ m₁ (d a) hp.1 hp.2 h.2 h.1
    dsimp only at hh
    rw [← mRel] at hh
    have cm : ((cut k m:Int):Rat)=(k:Rat)*m := clear m (mean_in_means p (a::L) f)
    have cm₀ : ((cut k m₀:Int):Rat)=(k:Rat)*m₀ := clear₀ m₀ (mean_in_means p L f₀)
    have cm₁ : ((cut k m₁:Int):Rat)=(k:Rat)*m₁ := clear₁ m₁ (mean_in_means p L f₁)
    have h0 : (((cut k m₀-cut k m):Int):Rat)=(k:Rat)*(m₀-m) := by
      rw [Rat.intCast_sub,cm₀,cm]
      grind
    have h1 : (((cut k m₁-cut k m):Int):Rat)=(k:Rat)*(m₁-m) := by
      rw [Rat.intCast_sub,cm₁,cm]
      grind
    have convert (z : Int) (x : Rat) (hc : (z:Rat)=(k:Rat)*x) (hl : -d a≤x)
        (hr : x≤d a) : z.natAbs≤c a := by
      have lo := Rat.mul_le_mul_of_nonneg_left hl (Rat.natCast_nonneg (a := k))
      have hi := Rat.mul_le_mul_of_nonneg_left hr (Rat.natCast_nonneg (a := k))
      exact cast_bounds z (c a) (by grind) (by grind)
    have center : (1-p a)*(((cut k m₀-cut k m):Int):Rat) +
        p a*(((cut k m₁-cut k m):Int):Rat)=0 := by rw [h0,h1]; grind
    let C := (c a:Rat)
    let q := (k:Rat)*(m₁-m₀)
    have ql : -C≤q := by
      have g := Rat.mul_le_mul_of_nonneg_left
        (show -d a≤m₁-m₀ by have h' : m₀≤m₁+d a := h.2; grind) (Rat.natCast_nonneg (a := k))
      dsimp [q,C]
      grind
    have qh : q≤C := by
      have g := Rat.mul_le_mul_of_nonneg_left
        (show m₁-m₀≤d a by have h' : m₁≤m₀+d a := h.1; grind) (Rat.natCast_nonneg (a := k))
      dsimp [q,C]
      grind
    have qc : q*q≤C*C := by
      by_cases qp : 0≤q
      · exact RatBounds.square_mono qp qh
      · have qn : 0≤-q := by grind
        have qb : -q≤C := by grind
        have t := RatBounds.square_mono qn qb
        grind
    have m0cast : (((cut k m₀-cut k m):Int):Rat) = -(p a*q) := by rw [h0,mRel]; dsimp [q]; grind
    have m1cast : (((cut k m₁-cut k m):Int):Rat) = (1-p a)*q := by rw [h1,mRel]; dsimp [q]; grind
    have ep : 0≤p a*(1-p a) := Rat.mul_nonneg hp.1 (by grind)
    have pp : p a*(1-p a)≤p a := by
      simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (show 1-p a≤1 by grind) hp.1
    have C0 : 0≤C := Rat.natCast_nonneg
    have second : (1-p a)*(((cut k m₀-cut k m):Int):Rat)*(((cut k m₀-cut k m):Int):Rat) +
        p a*(((cut k m₁-cut k m):Int):Rat)*(((cut k m₁-cut k m):Int):Rat)≤p a*(C*C) := by
      rw [m0cast,m1cast]
      have eq : (1-p a)*(-(p a*q))*(-(p a*q)) + p a*((1-p a)*q)*((1-p a)*q) = (p a*(1-p a))*(q*q) := by grind
      rw [eq]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left qc ep)
        (Rat.mul_le_mul_of_nonneg_right pp (Rat.mul_nonneg C0 C0))
    exact .flip hp.1 hp.2 (convert _ _ h0 hh.1 hh.2.1) (convert _ _ h1 hh.2.2.1 hh.2.2.2)
      center (Rat.mul_nonneg hp.1 (Rat.mul_nonneg C0 C0)) second
      (ih nd' f₀ law' (width' false) caps' clear₀)
      (ih nd' f₁ law' (width' true) caps' clear₁)

theorem reveal_valid (p : α→Rat) (L : List α) (nd : L.Nodup)
    (f : (α→Bool)→Rat) (d : α→Rat) (c : α→Nat) (k : Nat)
    (law : ∀ a∈L, 0≤p a ∧ p a≤1)
    (width : ∀ a∈L, HasWidth f a (d a))
    (caps : ∀ a∈L, (k:Rat)*d a≤(c a:Rat))
    (clear : Cleared (allMeans p L f) k) :
    (reveal p k L f).Valid (L.map c) := by
  have h := (reveal_variance p L nd f d c k law width caps clear).valid
  simpa [List.map_map,Function.comp_def] using h


end BHPT.Coins
