module
public import BHPT.CoinEvent
public import BHPT.CoinTests

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

def overlay (A : List α) (ω σ : α→Bool) : α→Bool :=
  fun a => if a∈A then ω a else σ a

theorem expectation_perm (p : α→Rat) {A Z : List α} (h : A.Perm Z) (nd : A.Nodup)
    (f : (α→Bool)→Rat) : expectation p A f=expectation p Z f := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    change (1-p a)*expectation p _ (fun ω => f (put ω a false)) + p a*expectation p _ (fun ω => f (put ω a true)) = _
    simp only [expectation,ih (List.nodup_cons.mp nd).2]
  | swap a b L =>
    have ne : a≠b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have eq (u w : Bool) : (fun ω => f (put (put ω a u) b w))=(fun ω => f (put (put ω b w) a u)) :=
      funext (fun ω => congrArg f (put_comm ω ne u w))
    simp only [expectation,eq]
    grind
  | trans h j ih kj =>
    exact (ih nd f).trans (kj (h.nodup_iff.mp nd) f)

theorem overlay_cons (a : α) (A : List α) (ω σ : α→Bool) (b : Bool) :
    overlay (a::A) (put ω a b) σ=put (overlay A ω σ) a b := by
  funext x
  by_cases he : x=a
  · subst x
    simp [overlay]
  · by_cases h : x∈A <;> simp [overlay,put,he,h]

theorem overlay_put (A : List α) {a : α} (ha : a∈A) (ω σ : α→Bool) (b : Bool) :
    overlay A (put ω a b) σ=put (overlay A ω σ) a b := by
  funext x
  by_cases he : x=a
  · subst x
    simp [overlay,ha]
  · by_cases h : x∈A <;> simp [overlay,put,he,h]

theorem expectation_overlay (p : α→Rat) (A Z : List α) (f : (α→Bool)→Rat) :
    expectation p (A++Z) f=
      expectation p A (fun ω => expectation p Z (fun σ => f (overlay A ω σ))) := by
  induction A generalizing f with
  | nil =>
    simp only [List.nil_append,expectation]
    rfl
  | cons a A ih =>
    simp only [List.cons_append,expectation,ih,overlay_cons]

def conditionalMean (p : α→Rat) (A Z : List α) (f : (α→Bool)→Rat) (ω : α→Bool) : Rat :=
  expectation p Z (fun σ => f (overlay A ω σ))

theorem expectation_cond (p : α→Rat) (L : List α) (nd : L.Nodup) (keep : α→Bool)
    (f : (α→Bool)→Rat) :
    expectation p L f=
      expectation p (L.filter keep) (conditionalMean p (L.filter keep) (L.filter fun a => !keep a) f) := by
  unfold conditionalMean
  rw [←expectation_overlay]
  exact expectation_perm p (List.filter_append_perm keep L).symm nd f

theorem conditional_width (p : α→Rat) (A Z : List α) (law : ∀ a∈Z,0≤p a ∧ p a≤1)
    (f : (α→Bool)→Rat) {a : α} {D : Rat} (ha : a∈A) (w : HasWidth f a D) :
    HasWidth (conditionalMean p A Z f) a D := by
  intro ω
  unfold conditionalMean
  simp only [overlay_put A ha]
  constructor
  · rw [←exp_const p Z D,←exp_add]
    exact exp_mono p Z law _ _ (fun σ => (w (overlay A ω σ)).1)
  · rw [←exp_const p Z D,←exp_add]
    exact exp_mono p Z law _ _ (fun σ => (w (overlay A ω σ)).2)

theorem two_events (x m c δ₀ δ₁ : Rat) :
    indicator (decide (δ₀+δ₁≤x-c))≤
      indicator (decide (δ₀≤m-c))+indicator (decide (δ₁≤x-m)) := by
  by_cases h : δ₀+δ₁≤x-c <;> by_cases u : δ₀≤m-c <;> by_cases w : δ₁≤x-m <;>
    simp [indicator,h,u,w] <;> grind

/-- Adaptive second exposures are valid for a common raw sample. Each
test exposes a fixed first set; its second fixed-complement experiment
can read an outcome-dependent subset, accounted for by the bound
uniformly in the first result. -/
theorem two_stage_tail (p : α→Rat) (L : List α) (nd : L.Nodup)
    (law : ∀ a∈L,0≤p a ∧ p a≤1) (keep : α→Bool) (f : (α→Bool)→Rat)
    (δ₀ δ₁ loss₀ loss₁ : Rat)
    (letA : expectation p (L.filter keep)
      (upperEvent (conditionalMean p (L.filter keep) (L.filter fun a => !keep a) f)
        (expectation p L f) δ₀)≤loss₀)
    (letZ : ∀ ω,expectation p (L.filter fun a => !keep a)
      (upperEvent (fun σ => f (overlay (L.filter keep) ω σ))
        (conditionalMean p (L.filter keep) (L.filter fun a => !keep a) f ω) δ₁)≤loss₁) :
    expectation p L (upperEvent f (expectation p L f) (δ₀+δ₁))≤loss₀+loss₁ := by
  let A := L.filter keep
  let Z := L.filter fun a => !keep a
  let m := conditionalMean p A Z f
  let c := expectation p L f
  have az (a : α) (ha : a∈A) := law a (List.mem_filter.mp ha).1
  have zz (a : α) (ha : a∈Z) := law a (List.mem_filter.mp ha).1
  rw [expectation_cond p L nd keep (upperEvent f c (δ₀+δ₁))]
  change expectation p A (fun ω => expectation p Z
    (fun σ => upperEvent f c (δ₀+δ₁) (overlay A ω σ))) ≤ _
  have pair ω : expectation p Z (fun σ => upperEvent f c (δ₀+δ₁) (overlay A ω σ)) ≤
      upperEvent m c δ₀ ω + loss₁ := by
    have h := exp_mono p Z zz _ _ (fun σ => two_events (f (overlay A ω σ)) (m ω) c δ₀ δ₁)
    rw [exp_add,exp_const] at h
    exact Rat.le_trans h (Rat.add_le_add_left.mpr (letZ ω))
  have b := exp_mono p A az _ _ pair
  rw [exp_add,exp_const] at b
  exact Rat.le_trans b (Rat.add_le_add_right.mpr letA)

end BHPT.Coins
