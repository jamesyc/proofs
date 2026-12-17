module
public import BHPT.AtomReadProducts
public import BHPT.CoinSimultaneous
public import BHPT.InfluenceCauchy

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

/-- A possibly signed score on one physical test, with its honest
finite read set and the full range length, not an independence
assumption between terms. -/
structure RangedRead (α : Type) [DecidableEq α] extends ReadTerm α where
  width : Rat
  width_nonneg : 0≤width
  range : ∀ ω σ,eval ω≤eval σ+width

def scoreOf (T : List (RangedRead α)) (ω : α→Bool) : Rat :=
  (T.map (fun t => t.eval ω)).sum

def addressWidth (T : List (RangedRead α)) (a : α) : Rat :=
  (T.map (fun t => if a∈t.addresses then t.width else 0)).sum

theorem address_width_nonneg (T : List (RangedRead α)) (a : α) : 0≤addressWidth T a := by
  exact Nibble.sum_nonneg T _ (fun t _ => by split <;> first | exact t.width_nonneg | exact Rat.le_refl)

theorem read_function_unchanged {t : ReadTerm α} {a : α} (h : a∉t.addresses)
    (ω : α→Bool) (b : Bool) : t.eval (put ω a b)=t.eval ω := by
  apply t.reads
  intro u hu
  exact put_other b (fun e => h (e ▸ hu))

theorem read_term_spread (t : RangedRead α) (a : α) :
    HasWidth t.eval a (if a∈t.addresses then t.width else 0) := by
  intro ω
  by_cases h : a∈t.addresses
  · rw [ite_eq_left h]
    exact ⟨t.range _ _,t.range _ _⟩
  · have l := read_function_unchanged (t := t.toReadTerm) h ω false
    have r := read_function_unchanged (t := t.toReadTerm) h ω true
    change t.eval (put ω a false)=t.eval ω at l
    change t.eval (put ω a true)=t.eval ω at r
    rw [l,r,ite_eq_right h,Rat.add_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩

theorem read_score_spread (T : List (RangedRead α)) (a : α) :
    HasWidth (scoreOf T) a (addressWidth T a) := by
  intro ω
  induction T with
  | nil =>
    unfold scoreOf addressWidth
    simp only [List.map_nil,List.sum_nil,Rat.add_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons t T ih =>
    have h := read_term_spread t a ω
    have l := rat_add_le h.1 ih.1
    have r := rat_add_le h.2 ih.2
    unfold scoreOf addressWidth at *
    simp only [List.map_cons,List.sum_cons]
    exact ⟨by grind,by grind⟩

def rangeTotal (L : List α) (T : List (RangedRead α)) : Rat :=
  (T.map (fun t => ((L.filter (fun a => decide (a∈t.addresses))).length:Rat)*t.width)).sum

theorem exact_width_double_count (L : List α) (T : List (RangedRead α)) :
    (L.map (addressWidth T)).sum=rangeTotal L T := by
  unfold addressWidth rangeTotal
  rw [Nibble.rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have e : (fun a => if a∈t.addresses then t.width else 0)=
      fun a => if decide (a∈t.addresses) then t.width else 0 := by
    funext a
    simp only [decide_eq_true_eq]
  rw [e,←Nibble.sum_filter_as_ite,rat_sum_const]

theorem squared_width_budget (p : α→Rat) (L : List α) (T : List (RangedRead α))
    (law : ∀ a∈L,0≤p a ∧ p a≤1) (scale cap M : Rat) (s0 : 0≤scale) (cap0 : 0≤cap)
    (row : ∀ a∈L,addressWidth T a≤cap) (tot : rangeTotal L T≤M) :
    (L.map (fun a => 2*(scale*addressWidth T a)*(scale*addressWidth T a)*p a)).sum≤
      2*scale*scale*cap*M := by
  have f a (h : a∈L) :
      2*(scale*addressWidth T a)*(scale*addressWidth T a)*p a≤
      (2*scale*scale*cap)*addressWidth T a := by
    have w := address_width_nonneg T a
    have x := Rat.mul_nonneg s0 w
    have sq := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) x) x
    have g := Rat.mul_le_mul_of_nonneg_left (law a h).2 sq
    rw [Rat.mul_one] at g
    have g' := Rat.mul_le_mul_of_nonneg_left (row a h) (Rat.mul_nonneg s0 (Rat.mul_nonneg s0 w))
    grind
  have H := rat_sum_map_le L _ _ f
  rw [Nibble.rat_sum_map_scale,exact_width_double_count] at H
  have h0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) s0) s0) cap0
  exact Rat.le_trans H (Rat.mul_le_mul_of_nonneg_left tot h0)

/-- At the light-test stage a resource is read by finitely many
bounded terms. The probability budget follows from the exact total
read mass and the maximum read load per resource, allowing all tests
to use the same sample. -/
theorem read_score_tail (p : α→Rat) (L : List α) (nd : L.Nodup) (T : List (RangedRead α))
    (law : ∀ a∈L,0≤p a ∧ p a≤1)
    (scale cap M δ : Rat) (s0 : 0≤scale) (cap0 : 0≤cap) (δ0 : 0≤δ)
    (width : ∀ a∈L,addressWidth T a≤cap) (tot : rangeTotal L T≤M)
    (step : scale*cap≤1/2) (sq : 2*scale*scale*cap*M≤1/2) (r : Nat) (r0 : 0<r) :
    (1+scale*(δ/(r:Rat)))^r *
      expectation p L (fun ω => indicator (decide (δ≤scoreOf T ω-expectation p L (scoreOf T))))≤2 :=
  bernoulli_differences p L nd (scoreOf T) (addressWidth T) law (fun a _ => read_score_spread T a)
    scale δ s0 δ0 r r0
    (fun a aL => Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (width a aL) s0) step)
    (Rat.le_trans (squared_width_budget p L T law scale cap M s0 cap0 width tot) sq)

end BHPT.Coins
