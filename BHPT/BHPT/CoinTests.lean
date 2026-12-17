module
public import BHPT.CoinTail
public import BHPT.CoinMarginals

@[expose] public section

namespace BHPT.Coins

variable {α : Type} [DecidableEq α]

structure TestTerm (α : Type) where
  bits : List (α×Bool)
  weight : Rat
  nonneg : 0≤weight

def TestTerm.score (t : TestTerm α) (ω : α→Bool) : Rat :=
  t.weight*indicator (takes t.bits ω)

def TestTerm.inspects (t : TestTerm α) (a : α) : Bool :=
  decide (a∈t.bits.map Prod.fst)

theorem TestTerm.inspects_iff {t : TestTerm α} {a : α} :
    t.inspects a=true ↔ a∈t.bits.map Prod.fst := by
  simp only [TestTerm.inspects,decide_eq_true_eq]

def TestTerm.sensitivity (t : TestTerm α) (a : α) : Rat :=
  if a∈t.bits.map Prod.fst then t.weight else 0

def score (T : List (TestTerm α)) (ω : α→Bool) : Rat :=
  (T.map fun t => t.score ω).sum

def sensitivity (T : List (TestTerm α)) (a : α) : Rat :=
  (T.map fun t => t.sensitivity a).sum

theorem takes_unchanged (bits : List (α×Bool)) {a : α} (outside : a∉bits.map Prod.fst)
    (ω : α→Bool) (v : Bool) : takes bits (put ω a v)=takes bits ω := by
  apply Bool.eq_iff_iff.mpr
  simp only [takes,List.all_eq_true]
  constructor <;> intro h z hz
  · have ne : z.1≠a := fun e => outside (List.mem_map.mpr ⟨z,hz,e⟩)
    have h' := h z hz
    rwa [put_other v ne] at h'
  · have ne : z.1≠a := fun e => outside (List.mem_map.mpr ⟨z,hz,e⟩)
    rw [put_other v ne]
    exact h z hz

theorem term_has_width (t : TestTerm α) (a : α) :
    HasWidth t.score a (t.sensitivity a) := by
  intro ω
  by_cases h : a∈t.bits.map Prod.fst
  · unfold TestTerm.sensitivity TestTerm.score
    rw [ite_eq_left h]
    have hw := t.nonneg
    cases takes t.bits (put ω a true) <;> cases takes t.bits (put ω a false) <;>
      constructor <;> simp [indicator,Rat.zero_add] <;> grind
  · unfold TestTerm.sensitivity TestTerm.score
    rw [ite_eq_right h,takes_unchanged t.bits h ω true,takes_unchanged t.bits h ω false]
    simp only [Rat.add_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩

theorem score_has_width (T : List (TestTerm α)) (a : α) :
    HasWidth (score T) a (sensitivity T a) := by
  intro ω
  induction T with
  | nil =>
    change (0:Rat)≤0+0 ∧ (0:Rat)≤0+0
    exact ⟨by grind,by grind⟩
  | cons t T ih =>
    obtain ⟨h₀,h₁⟩ := term_has_width t a ω
    obtain ⟨g₀,g₁⟩ := ih
    unfold score sensitivity at *
    simp only [List.map_cons,List.sum_cons]
    have h₀' := rat_add_le h₀ g₀
    have h₁' := rat_add_le h₁ g₁
    exact ⟨by grind,by grind⟩

theorem rat_sum_map_le (L : List β) (f g : β→Rat) (h : ∀ z∈L, f z≤g z) :
    (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => exact Rat.le_refl
  | cons z L ih => exact rat_add_le (h z (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem rat_sum_const (L : List β) (c : Rat) : (L.map fun _ => c).sum=(L.length:Rat)*c := by
  induction L with
  | nil => exact (Rat.zero_mul c).symm
  | cons z L ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Rat.natCast_add]
    grind

theorem sensitivity_filter (T : List (TestTerm α)) (a : α) :
    sensitivity T a = ((T.filter fun t => t.inspects a).map TestTerm.weight).sum := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    let p : TestTerm α→Bool := fun u => u.inspects a
    change t.sensitivity a+sensitivity T a = ((t::T).filter p |>.map TestTerm.weight).sum
    rw [List.filter_cons]
    by_cases h : a∈t.bits.map Prod.fst
    · have hp : p t=true := TestTerm.inspects_iff.mpr h
      rw [ite_eq_left hp]
      simp only [List.map_cons,List.sum_cons,TestTerm.sensitivity,ite_eq_left h]
      exact congrArg (t.weight+·) ih
    · have hp : ¬p t=true := fun e => h (TestTerm.inspects_iff.mp e)
      rw [ite_eq_right hp]
      simp only [TestTerm.sensitivity,ite_eq_right h,Rat.zero_add]
      exact ih

theorem sensitivity_cardinal (T : List (TestTerm α)) (a : α) {B : Nat} {W : Rat}
    (w0 : 0≤W) (bound : ∀ t∈T,t.weight≤W)
    (card : (T.filter fun t => t.inspects a).length≤B) :
    sensitivity T a≤(B:Rat)*W := by
  rw [sensitivity_filter]
  have h := rat_sum_map_le (T.filter fun t => t.inspects a)
    TestTerm.weight (fun _ => W) (fun z hz => bound z (List.mem_filter.mp hz).1)
  rw [rat_sum_const] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr card) w0)

end BHPT.Coins
