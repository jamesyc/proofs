module
public import Pivot.Local.Bookend

/-! # Expanding a mixture of singleton and free rows

A fixed row prescribes the label for an adjacent free row; consecutive
fixed rows can meet directly. At a free row at most one initial label
has to be avoided, and then only when the next row is fixed or this is
the final row. Three labels suffice.
-/
@[expose] public section
namespace Pivot.Mixed
variable {α : Type} (d : α → Option Nat) (X : List Nat) (R : α → α → Prop)
  (t : Nat)

def labels (x : α) : List Nat :=
  match d x with
  | none => X
  | some a => [a]

def Edge (p q : α × Nat) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
  (R p.1 q.1 ∧ (p.2 = q.2 ∨ d p.1 ≠ none ∧ d q.1 ≠ none))

def Good (S : α → Prop) (x z : α) : Prop :=
  (∀ a, d x = some a → Hamilton (Sheet S (labels d X)) (Edge d R) (x,a) (z,t)) ∧
  (d x = none → ∃ b : Option Nat,
    (∀ a, b = some a → a = t ∨ ∃ y, S y ∧ R x y ∧ d y = some a) ∧
    ∀ a ∈ X, b ≠ some a → Hamilton (Sheet S (labels d X)) (Edge d R) (x,a) (z,t))

private theorem single {x : α} {a : Nat} (hx : d x = some a) :
    Hamilton (Sheet (fun z => z = x) (labels d X)) (Edge d R) (x,a) (x,a) := by
  apply (Hamilton.singleton (x,a) _).congr
  rintro ⟨z,c⟩
  simp only [Sheet,Prod.mk.injEq]
  exact and_congr_right (by intro e; subst z; simp [labels,hx])

private theorem free {x : α} {a b : Nat} (hx : d x = none) (ma : a ∈ X) (mb : b ∈ X)
    (ne : a ≠ b) : Hamilton (Sheet (fun z => z = x) (labels d X)) (Edge d R) (x,a) (x,b) := by
  refine (clique X ma mb ne).map (fun a => (x,a)) ?_ ?_ ?_
  · intro i _ j _ e; exact congrArg Prod.snd e
  · exact fun _ _ _ _ f => .inl ⟨rfl,f⟩
  · rintro ⟨z,c⟩
    constructor
    · rintro ⟨e,h⟩
      change z = x at e
      subst z
      exact ⟨c,by simpa [labels,hx] using h,rfl⟩
    · rintro ⟨i,hi,e⟩; cases e; exact ⟨rfl,by simpa [labels,hx]⟩

private theorem prepend {x y z : α} {T : α → Prop} {a b c : Nat} (nt : ¬ T x)
    (front : Hamilton (Sheet (fun w => w = x) (labels d X)) (Edge d R) (x,a) (x,b))
    (tail : Hamilton (Sheet T (labels d X)) (Edge d R) (y,c) (z,t))
    (edge : R x y) (seam : b = c ∨ d x ≠ none ∧ d y ≠ none) :
    Hamilton (Sheet (fun w => w = x ∨ T w) (labels d X)) (Edge d R) (x,a) (z,t) := by
  apply (front.join tail (fun _ h h' => nt (h.1 ▸ h'.1)) (.inr ⟨edge,seam⟩)).congr
  exact fun _ => or_and_right.symm

/-- A free vertex lying between two fixed vertices with the same
label would force those two vertices to coincide. -/
theorem expand {S : α → Prop} {x z : α} {a : Nat}
    (path : Hamilton S R x z) (start : d x = some a) (finish : d z = none)
    (many : ∃ p q r, p ∈ X ∧ q ∈ X ∧ r ∈ X ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (mt : t ∈ X) (fixed : ∀ u, S u → ∀ i, d u = some i → i ∈ X ∧ i ≠ t)
    (unique : ∀ u v w, S u → S v → S w → R u v → R v w → d v = none →
      ∀ i, d u = some i → d w = some i → u = w) :
    Hamilton (Sheet S (labels d X)) (Edge d R) (x,a) (z,t) := by
  suffices Good d X R t S x z from this.1 a start
  refine path.inductRows (fun T u v =>
    (∀ w, T w → S w) → d v = none → Good d X R t T u v)
    ?_ ?_ (fun _ h => h) finish
  · intro u _ e
    constructor
    · intro i hi; rw [e] at hi; contradiction
    · intro _
      refine ⟨some t,fun i hi => .inl (Option.some.inj hi).symm,?_⟩
      intro i mi ne
      exact free d X R e mi mt (fun eq => ne (congrArg some eq.symm))
  · intro u v w T nt edge tail ih sub endW
    have su := sub u (.inl rfl)
    have sv := sub v (.inr tail.ends.1)
    have good := ih (fun i hi => sub i (.inr hi)) endW
    constructor
    · intro i ei
      have front := single d X R ei
      cases ev : d v with
      | some j =>
        exact prepend d X R t nt front (good.1 j ev) edge
          (.inr ⟨by simp [ei],by simp [ev]⟩)
      | none =>
        obtain ⟨b,bad,last⟩ := good.2 ev
        obtain ⟨mi,it⟩ := fixed _ su i ei
        have ok : b ≠ some i := by
          intro f
          obtain ⟨s,hs,vs,es⟩ := (bad i f).resolve_left it
          have ue := unique u v s su sv (sub s (.inr hs)) edge vs ev i ei es
          exact nt (ue.symm ▸ hs)
        exact prepend d X R t nt front (last _ mi ok) edge (.inl rfl)
    · intro eu
      cases ev : d v with
      | some j =>
        refine ⟨some j,?_,?_⟩
        · intro i e; cases e; exact .inr ⟨v,.inr tail.ends.1,edge,ev⟩
        · intro i hi neq
          have ij : i ≠ j := fun he => neq (congrArg some he.symm)
          exact prepend d X R t nt (free d X R eu hi (fixed v sv j ev).1 ij)
            (good.1 _ ev) edge (.inl rfl)
      | none =>
        obtain ⟨b,_,last⟩ := good.2 ev
        refine ⟨none,by intro _ h; contradiction,?_⟩
        intro i hi _
        obtain ⟨j,mj,ij,jb⟩ := thirdLabel many i (b.getD t)
        have ok : b ≠ some j := by intro e; rw [e] at jb; exact jb rfl
        exact prepend d X R t nt (free d X R eu hi mj ij) (last j mj ok) edge (.inl rfl)

end Pivot.Mixed
