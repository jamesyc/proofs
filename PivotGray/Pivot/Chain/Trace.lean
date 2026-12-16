module
public import Pivot.Chain

/-!
# Tracing an exterior parent map to a promoted vertex

No finiteness is needed. A partition of the parent domain is a pair
of disjoint embeddings with inverse. During projection, vertices on
the left become roots and the choices on the right are frozen.
The trace of a head records which promoted vertex it meets, or that
it reaches the old sink.
-/
@[expose] public section
namespace Pivot

/-- A partition with explicitly identified parts. -/
structure Split (A B V : Type) where
  lo : A → V
  hi : B → V
  tag : V → A ⊕ B
  tag_lo : ∀ a, tag (lo a) = .inl a
  tag_hi : ∀ b, tag (hi b) = .inr b
  onto : ∀ v, (∃ a, v = lo a) ∨ ∃ b, v = hi b

namespace Split
variable {A B V : Type} (D : Split A B V)

theorem lo_inj {i j : A} (h : D.lo i = D.lo j) : i = j := by
  have := congrArg D.tag h
  simpa [D.tag_lo] using this

theorem hi_inj {i j : B} (h : D.hi i = D.hi j) : i = j := by
  have := congrArg D.tag h
  simpa [D.tag_hi] using this

theorem disj (i : A) (j : B) : D.lo i ≠ D.hi j := by
  intro h
  have := congrArg D.tag h
  simp [D.tag_lo,D.tag_hi] at this

/-- Combine assignments on the two parts. -/
def paste {X : Type} (x : A → X) (y : B → X) (v : V) := Sum.elim x y (D.tag v)

@[simp] theorem paste_lo {X : Type} (x : A → X) (y : B → X) (i : A) :
    D.paste x y (D.lo i) = x i := by simp [paste,D.tag_lo]

@[simp] theorem paste_hi {X : Type} (x : A → X) (y : B → X) (j : B) :
    D.paste x y (D.hi j) = y j := by simp [paste,D.tag_hi]

theorem paste_eta {X : Type} (f : V → X) :
    D.paste (f ∘ D.lo) (f ∘ D.hi) = f := by
  funext v
  rcases D.onto v with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp

theorem paste_inj {X : Type} {x x' : A → X} {y y' : B → X}
    (he : D.paste x y = D.paste x' y') : x = x' ∧ y = y' := by
  exact ⟨funext fun i => by simpa using congrFun he (D.lo i),
    funext fun j => by simpa using congrFun he (D.hi j)⟩

theorem flip_lo {X : Type} {x x' : A → X} (y : B → X)
    (h : Flip x x') : Flip (D.paste x y) (D.paste x' y) := by
  obtain ⟨i,ne,eq⟩ := h
  refine ⟨D.lo i, by simpa, ?_⟩
  intro v hv
  rcases D.onto v with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simpa using eq j (fun e => hv (congrArg D.lo e))
  · simp

theorem flip_hi {X : Type} (x : A → X) {y y' : B → X}
    (h : Flip y y') : Flip (D.paste x y) (D.paste x y') := by
  obtain ⟨i,ne,eq⟩ := h
  refine ⟨D.hi i, by simpa, ?_⟩
  intro v hv
  rcases D.onto v with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp
  · simpa using eq j (fun e => hv (congrArg D.hi e))

/-- Collapse all promoted vertices to a single sink for exterior feasibility. -/
def outside : Option V → Option B
  | none => none
  | some v => Sum.elim (fun _ => none) some (D.tag v)

@[simp] theorem outside_none : D.outside none = none := rfl
@[simp] theorem outside_lo (i : A) : D.outside (some (D.lo i)) = none := by
  simp [outside,D.tag_lo]
@[simp] theorem outside_hi (j : B) : D.outside (some (D.hi j)) = some j := by
  simp [outside,D.tag_hi]

variable (q : B → Option V)

/-- The path beginning at a given head stops at a specific promoted
vertex or at the original sink. Distinct labels are not identified. -/
inductive Trace : Option V → Option A → Prop where
  | sink : Trace none none
  | here (i : A) : Trace (some (D.lo i)) (some i)
  | next {j : B} {z : Option A} : Trace (q j) z → Trace (some (D.hi j)) z

/-- Validity of the fixed exterior assignment. -/
def OutsideOK : Prop := ∀ j, Escapes (D.outside ∘ q) j

theorem Trace.unique {v : Option V} {z : Option A} (h : D.Trace q v z) :
    ∀ {z'}, D.Trace q v z' → z = z' := by
  induction h with
  | sink =>
    intro z' h'
    cases h'
    rfl
  | here i =>
    intro z' h'
    generalize he : some (D.lo i) = u at h'
    cases h' with
    | sink => cases he
    | here i' => rw [D.lo_inj (Option.some.inj he)]
    | next => exact False.elim (D.disj _ _ (Option.some.inj he))
  | @next j z h ih =>
    intro z' h'
    generalize he : some (D.hi j) = u at h'
    cases h' with
    | sink => cases he
    | here i' => exact False.elim (D.disj _ _ (Option.some.inj he).symm)
    | @next j' z' h' =>
      have e := D.hi_inj (Option.some.inj he)
      subst j'
      exact ih h'

private theorem trace_exists_hi {j : B} (h : Escapes (D.outside ∘ q) j) :
    ∃ z, D.Trace q (some (D.hi j)) z := by
  induction h with
  | @exit j he =>
    change D.outside (q j) = none at he
    have : ∃ z, D.Trace q (q j) z := by
      cases hv : q j with
      | none => exact ⟨none,.sink⟩
      | some v =>
        rcases D.onto v with ⟨i,rfl⟩ | ⟨b,rfl⟩
        · exact ⟨_,.here i⟩
        · simp [hv] at he
    obtain ⟨z,hz⟩ := this
    exact ⟨z,.next hz⟩
  | @step j b he _ ih =>
    change D.outside (q j) = some b at he
    have : q j = some (D.hi b) := by
      cases hv : q j with
      | none => simp [hv] at he
      | some v =>
        rcases D.onto v with ⟨i,rfl⟩ | ⟨j',rfl⟩
        · simp [hv] at he
        · simp [hv] at he
          rw [he]
    obtain ⟨z,hz⟩ := ih
    exact ⟨z,.next (this.symm ▸ hz)⟩

theorem trace_exists (h : D.OutsideOK q) (v : Option V) : ∃ z, D.Trace q v z := by
  cases v with
  | none => exact ⟨_,.sink⟩
  | some v =>
    rcases D.onto v with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨_,.here i⟩
    · exact D.trace_exists_hi q (h b)

/-- Total projection. The value on a head trapped in an exterior
cycle is irrelevant: all uses for lifting require exterior feasibility. -/
noncomputable def resolve (v : Option V) : Option A := by
  classical
  exact if h : ∃ z, D.Trace q v z then Classical.choose h else none

theorem resolve_eq {v z} (h : D.Trace q v z) : D.resolve q v = z := by
  classical
  unfold resolve
  rw [dite_eq_left (show ∃ w, D.Trace q v w from ⟨z,h⟩)]
  exact Trace.unique D q (Classical.choose_spec _) h

@[simp] theorem resolve_none : D.resolve q none = none := D.resolve_eq q .sink

@[simp] theorem resolve_lo (i : A) : D.resolve q (some (D.lo i)) = some i :=
  D.resolve_eq q (.here i)

theorem resolve_hi (h : D.OutsideOK q) (j : B) :
    D.resolve q (some (D.hi j)) = D.resolve q (q j) := by
  obtain ⟨z,hz⟩ := D.trace_exists q h (q j)
  exact (D.resolve_eq q (.next hz)).trans (D.resolve_eq q hz).symm

theorem trace_resolve (h : D.OutsideOK q) (v : Option V) :
    D.Trace q v (D.resolve q v) := by
  obtain ⟨z,hz⟩ := D.trace_exists q h v
  rwa [D.resolve_eq q hz]

/-- A valid full assignment restricts to a valid exterior assignment. -/
theorem restrict_outside {p : V → Option V} (he : ∀ j, p (D.hi j) = q j)
    (hp : ∀ v, Escapes p v) : D.OutsideOK q := by
  have aux : ∀ v, Escapes p v → ∀ j, v = D.hi j → Escapes (D.outside ∘ q) j := by
    intro v h
    induction h with
    | exit h =>
      intro j hj
      apply Escapes.exit
      rw [Function.comp_apply,← he,← hj,h,D.outside_none]
    | @step v w h _ ih =>
      intro j hj
      have hq : q j = some w := by rw [← he,← hj,h]
      rcases D.onto w with ⟨i,rfl⟩ | ⟨b,rfl⟩
      · apply Escapes.exit
        rw [Function.comp_apply,hq,D.outside_lo]
      · apply Escapes.step (j := b)
        · rw [Function.comp_apply,hq,D.outside_hi]
        · exact ih b rfl
  exact fun j => aux _ (hp _) j rfl

/-- Escaping from a vertex implies escaping after tracing past every
exterior segment. -/
theorem project_escapes {p : V → Option V} (he : ∀ j, p (D.hi j) = q j)
    (ok : D.OutsideOK q) (v : V) (hp : Escapes p v) :
    ∀ i, D.resolve q (some v) = some i →
      Escapes (fun a => D.resolve q (p (D.lo a))) i := by
  induction hp with
  | @exit v hv =>
    intro i hi
    rcases D.onto v with ⟨a,rfl⟩ | ⟨j,rfl⟩
    · simp at hi
      subst i
      exact Escapes.exit (by simp [hv])
    · rw [D.resolve_hi q ok,← he,hv,D.resolve_none] at hi
      cases hi
  | @step v w hv _ ih =>
    intro i hi
    rcases D.onto v with ⟨a,rfl⟩ | ⟨j,rfl⟩
    · simp at hi
      subst i
      cases hc : D.resolve q (some w) with
      | none => exact Escapes.exit (by simp only [hv,hc])
      | some a' => exact Escapes.step (j := a') (by simp only [hv,hc]) (ih a' hc)
    · rw [D.resolve_hi q ok,← he,hv] at hi
      exact ih i hi

/-- Escaping after tracing suffices for escaping in the full assignment. -/
theorem lift_trace {p : V → Option V} (he : ∀ j, p (D.hi j) = q j)
    {v z} (h : D.Trace q v z)
    (hz : ∀ i, z = some i → Escapes p (D.lo i)) : ∀ w, v = some w → Escapes p w := by
  induction h with
  | sink => intro w hw; cases hw
  | here i => intro w hw; cases hw; exact hz i rfl
  | @next j z h ih =>
    intro w hw
    cases hw
    cases hq : q j with
    | none => exact Escapes.exit ((he j).trans hq)
    | some w' => exact Escapes.step ((he j).trans hq) (ih hz w' hq)

theorem lift_escapes {p : V → Option V} (he : ∀ j, p (D.hi j) = q j)
    (ok : D.OutsideOK q) (i : A) (h : Escapes (fun a => D.resolve q (p (D.lo a))) i) :
    Escapes p (D.lo i) := by
  induction h with
  | @exit i hi =>
    change D.resolve q (p (D.lo i)) = none at hi
    have ht := D.trace_resolve q ok (p (D.lo i))
    rw [hi] at ht
    cases hv : p (D.lo i) with
    | none => exact Escapes.exit hv
    | some w => exact Escapes.step hv (D.lift_trace q he ht (by simp) w hv)
  | @step i j hi _ ih =>
    change D.resolve q (p (D.lo i)) = some j at hi
    have ht := D.trace_resolve q ok (p (D.lo i))
    rw [hi] at ht
    cases hv : p (D.lo i) with
    | none => exact Escapes.exit hv
    | some w => exact Escapes.step hv (D.lift_trace q he ht (by simpa) w hv)

/-- Exact promotion equivalence, with no connectivity or degree hypothesis. -/
theorem escapes_iff (p : V → Option V) (he : ∀ j, p (D.hi j) = q j) :
    (∀ v, Escapes p v) ↔
    D.OutsideOK q ∧ ∀ i, Escapes (fun a => D.resolve q (p (D.lo a))) i := by
  constructor
  · intro hp
    have ok := D.restrict_outside q he hp
    exact ⟨ok,fun i => D.project_escapes q he ok _ (hp (D.lo i)) i (D.resolve_lo q i)⟩
  · rintro ⟨ok,h⟩ v
    exact D.lift_trace q he (D.trace_resolve q ok (some v)) (fun i hi =>
      D.lift_escapes q he ok i (h i)) v rfl

end Split
end Pivot
