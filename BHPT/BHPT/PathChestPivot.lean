module
public import BHPT.PathChestMean

@[expose] public section

/-! Move all errors into rows that share a prescribed column t.
Here a transfer is signed: pairing the data at y with an independent
choice of b works exactly because the initial row sums vanish. -/
namespace BHPT.PathCase.Engine.Linear

variable {α β : Type} {L : List α} {M : List β}
  {G : α → β → Bool} {u e : Rat} {R : α → β → Rat}

structure Kernel (L : List α) (M : List β) (G : α → β → Bool)
    (e : Rat) (R : α → β → Rat) : Prop where
  exact : Margins L M (fun _ => 0) (fun _ => 0) R
  bound : ∀ x ∈ L, ∀ y ∈ M, Small e (R x y)
  fits : ∀ x ∈ L, ∀ y ∈ M, G x y ≠ true → R x y = 0

def triple (G : α → β → Bool) (y b t : β) (a : α) :=
  G a y && G a b && G a t

def pick (L : List α) (G : α → β → Bool) (y b t : β) :=
  mix L (triple G y b t)

structure Joint (L : List α) (M : List β) (G : α → β → Bool) (u : Rat) : Prop where
  left : 0 < mass L
  right : 0 < mass M
  single : ∀ x ∈ L, Blend M (G x) u (mix M (G x))
  common : ∀ y ∈ M, ∀ b ∈ M, ∀ t ∈ M,
    Blend L (triple G y b t) u (pick L G y b t)

def shift (L : List α) (M : List β) (G : α → β → Bool) (R : α → β → Rat)
    (t : β) : Allocation α β :=
  fun x y a b => (R x y*mix M (G x) b)*pick L G y b t a

namespace Joint
variable (p : Joint L M G u)
include p

theorem shift_squares (q : Kernel L M G e R) (t : β) (ht : t ∈ M) :
    Squares L M G (e*u*u) (shift L M G R t) := by
  constructor
  · intro x hx y hy a ha b hb
    have v := (p.single x hx).bound b hb (q.bound x hx y hy)
    rw [shift,Rat.mul_assoc (mass L),←Rat.mul_assoc (mass M)]
    exact (p.common y hy b hb t ht).bound a ha v
  · intro x hx y hy a ha b hb bad
    unfold shift
    by_cases xy : G x y = true
    · by_cases xb : G x b = true
      · have off : triple G y b t a ≠ true := by
          intro h
          simp only [triple,Bool.and_eq_true_iff] at h
          exact bad ⟨xy,xb,h.1.1,h.1.2⟩
        rw [(p.common y hy b hb t ht).fits _ ha off,Rat.mul_zero]
      · rw [(p.single x hx).fits _ hb xb,Rat.mul_zero,Rat.zero_mul]
    · rw [q.fits _ hx _ hy xy,Rat.zero_mul,Rat.zero_mul]

theorem shift_first (q : Kernel L M G e R) (t : β) (ht : t ∈ M)
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    direct L M (shift L M G R t) x y = R x y := by
  rw [direct,swap_total L M (fun a b => wedge (shift L M G R t) x y a b)]
  have f : total M (fun b => R x y * mix M (G x) b - R x b * mix M (G x) y) =
      R x y := by
    rw [sub_total,(p.single x hx).mean,total_mul,q.exact.rows _ hx,
      Rat.zero_mul,sub_nil]
  refine Eq.trans ?_ f
  apply total_eq
  intro b hb
  simp only [wedge,shift,sub_total]
  rw [(p.common y hy b hb t ht).mean,(p.common b hb y hy t ht).mean]

theorem shift_moved (q : Kernel L M G e R) (t : β) (ht : t ∈ M) :
    Kernel L M G (2*(e*u*u)) (moved L M (shift L M G R t)) := by
  have d := p.shift_squares q t ht
  refine ⟨⟨fun x _ => moves_zero .., ?_⟩,d.moved_bound p.left p.right,d.moved_zero⟩
  intro y hy
  rw [moves_same]
  refine Eq.trans ?_ (q.exact.cols y hy)
  exact total_eq fun x hx => p.shift_first q t ht x hx y hy

theorem gained (t : β) (ht : t ∈ M) (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (off : G x t ≠ true) :
    moved L M (shift L M G R t) x y = 0 := by
  apply total_zero
  intro a _
  apply total_zero
  intro b hb
  have v : triple G y b t x ≠ true := by simp [triple,off]
  have w : triple G b y t x ≠ true := by simp [triple,off]
  unfold wedge shift
  rw [(p.common y hy b hb t ht).fits x hx v,
    (p.common b hb y hy t ht).fits x hx w,Rat.mul_zero,Rat.mul_zero,Rat.sub_self]

end Joint
end BHPT.PathCase.Engine.Linear
