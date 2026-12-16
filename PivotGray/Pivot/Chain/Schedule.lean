module
public import Pivot.Chain.Excursion
public import Pivot.Chain.Weave

/-!
# Scheduling excursions

An active label may occur in regular rows and in defects of its own
type only. The two schedules below use the auxiliary orders independently,
without any restriction on how they meet the main row order.
-/
@[expose] public section
namespace Pivot.Defects

inductive Kind where
  | A (b : Nat)
  | F (e : Nat)
  deriving DecidableEq

variable {Y V : Type}

structure Layout (Y V : Type) where
  rows : Y → Prop
  Q : Y → Y → Prop
  R : V → V → Prop
  last : Y
  goal : V
  row : Y → V → Prop
  L : Y → V
  E : Y → V
  defect : Y → Option Kind
  active : Kind → Y → Prop
  block : Kind → Y → V → Prop
  left : Nat → Y → V
  endpt : Nat → Y → V

namespace Layout
variable (P : Layout Y V)

def Bad (k : Kind) (y : Y) : Prop := P.defect y = some k
def Regular (y : Y) : Prop := P.defect y = none
def core (k : Kind) (y : Y) (v : V) : Prop := P.row y v ∧ ¬ P.block k y v

/-- Conditions on the label orders, independent of the local path gadgets. -/
structure Orders : Prop where
  row_sym : ∀ {x y}, P.Q x y → P.Q y x
  sym : ∀ {x y}, P.R x y → P.R y x
  final : P.Regular P.last
  located : ∀ k y, P.active k y → P.rows y
  occurs : ∀ k y, P.rows y → P.Bad k y → P.active k y
  exact_type : ∀ k y, P.active k y → P.Regular y ∨ P.Bad k y
  listing : ∀ k, (∀ y, ¬ P.active k y) ∨ ∃ z, Hamilton (P.active k) P.Q P.last z
  contained : ∀ k y, P.active k y → ∀ v, P.block k y v → P.row y v
  unique : ∀ y, P.rows y → ∀ z, P.rows z → ∀ v, P.row y v → P.row z v → y = z
  sheets : ∀ y b c v, P.block (.A b) y v → P.block (.A c) y v → b = c
  seamL : ∀ x, P.rows x → ∀ y, P.rows y → P.Q x y → P.R (P.L x) (P.L y)
  seamE : ∀ x, P.rows x → ∀ y, P.rows y → P.Q x y → P.R (P.E x) (P.E y)

theorem regular_not_bad {y : Y} {k : Kind} (h : P.Regular y) (b : P.Bad k y) : False := by
  unfold Regular at h
  unfold Bad at b
  rw [h] at b
  contradiction

theorem bad_unique {i j : Kind} {y : Y} (h : P.Bad i y) (g : P.Bad j y) : i = j :=
  Option.some.inj (h.symm.trans g)

theorem Orders.identify {P : Layout Y V} (o : P.Orders) {y : Y} {i j : Kind}
    (hy : P.active i y) (hj : P.Bad j y) : i = j := by
  rcases o.exact_type _ _ hy with r | b
  · exact (P.regular_not_bad r hj).elim
  · exact P.bad_unique b hj

structure Schedule where
  M : Nat → Y → Y → Prop
  N : Nat → Y → List Y
  pairs : ∀ b, Pairing (P.active (.A b)) (P.Bad (.A b)) P.Q (M b)
  groups : ∀ e, Groups (P.active (.F e)) (P.Bad (.F e)) P.Q (N e)

theorem Orders.schedule {P : Layout Y V} (o : P.Orders) : Nonempty P.Schedule := by
  have a : ∀ b, ∃ M, Pairing (P.active (.A b)) (P.Bad (.A b)) P.Q M := by
    intro b
    rcases o.listing (.A b) with empty | ⟨_,h⟩
    · exact ⟨fun _ _ => False,⟨by simp,by simp,by simp,by simp,
        fun d hd => (empty d hd).elim⟩⟩
    · exact pair h o.row_sym (P.regular_not_bad o.final)
  have f : ∀ e, ∃ N, Groups (P.active (.F e)) (P.Bad (.F e)) P.Q N := by
    intro e
    rcases o.listing (.F e) with empty | ⟨_,h⟩
    · exact ⟨_,(Groups.empty (P.Bad (.F e)) P.Q).congr (fun z => by simp [empty z])⟩
    · exact group h (P.regular_not_bad o.final)
  exact ⟨⟨fun b => Classical.choose (a b),fun e => Classical.choose (f e),
      fun b => Classical.choose_spec (a b),fun e => Classical.choose_spec (f e)⟩⟩

variable {P} (s : P.Schedule)

def Schedule.askA (g : Y) (b : Nat) := ∃ d, s.M b d g
def Schedule.askF (g : Y) (e : Nat) := s.N e g ≠ []

theorem Schedule.askA_info {g : Y} {b : Nat} (h : s.askA g b) :
    P.active (.A b) g ∧ ∃ d, P.active (.A b) d ∧ P.Bad (.A b) d ∧ P.Q d g := by
  obtain ⟨d,m⟩ := h
  obtain ⟨hd,hg,bad,edge,_⟩ := (s.pairs b).edge d g m
  exact ⟨hg,d,hd,bad,edge⟩

theorem Schedule.askF_info {g : Y} {e : Nat} (h : s.askF g e) :
    P.active (.F e) g ∧ ∃ d, P.active (.F e) d ∧ P.Bad (.F e) d ∧ P.Q g d := by
  have p := s.groups e
  have q := p.run g
  refine ⟨(p.host g h).1,?_⟩
  unfold askF at h
  cases k : s.N e g with
  | nil => contradiction
  | cons d ds =>
    rw [k] at q
    have f := q.2.2 d (by simp)
    exact ⟨d,f.1,f.2,q.2.1.1⟩

theorem Schedule.run_host (o : P.Orders) {e : Nat} {d g : Y} (h : d ∈ s.N e g) :
    P.Regular g ∧ P.active (.F e) g ∧ P.active (.F e) d ∧ P.Bad (.F e) d ∧ d ≠ g := by
  have p := s.groups e
  have hg := p.host g (fun q => by simp [q] at h)
  have hd := (p.run g).2.2 d h
  exact ⟨(o.exact_type _ _ hg.1).resolve_right hg.2,hg.1,hd.1,hd.2,
    fun he => hg.2 (he ▸ hd.2)⟩

end Layout
end Pivot.Defects
