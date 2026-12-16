module
public import Pivot.Chain.Network

/-!
# Redirection at an exterior vertex

Replace every exit of a rejected colour by a step back to a fixed
vertex d. The surviving assignments are exactly those exterior forests
in which d formerly reached an accepted colour. The colours can be
individual promoted roots or the original sink.
-/
@[expose] public section
namespace Pivot
namespace Split
variable {A B V : Type} (D : Split A B V) (d : B) (test : Option A → Prop)

/-- Interchange promoted and frozen coordinates. -/
def swap : Split B A V where
  lo := D.hi
  hi := D.lo
  tag v := Sum.elim Sum.inr Sum.inl (D.tag v)
  tag_lo b := by simp [D.tag_hi]
  tag_hi a := by simp [D.tag_lo]
  onto v := (D.onto v).symm

@[simp] theorem swap_lo (j : B) : D.swap.lo j = D.hi j := rfl
@[simp] theorem swap_hi (i : A) : D.swap.hi i = D.lo i := rfl
@[simp] theorem swap_paste {X : Type} (x : A → X) (y : B → X) :
    D.swap.paste y x = D.paste x y := by
  funext v
  rcases D.onto v with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp [paste,swap,D.tag_lo,D.tag_hi]

noncomputable def gate (z : Option A) : Option B := by
  classical
  exact if test z then none else some d

noncomputable def retarget : Option V → Option B
  | none => gate d test none
  | some v => Sum.elim (fun i => gate d test (some i)) some (D.tag v)

@[simp] theorem retarget_none : D.retarget d test none = gate d test none := rfl

@[simp] theorem retarget_lo (i : A) :
    D.retarget d test (some (D.lo i)) = gate d test (some i) := by
  simp [retarget,D.tag_lo]

@[simp] theorem retarget_hi (j : B) :
    D.retarget d test (some (D.hi j)) = some j := by simp [retarget,D.tag_hi]

theorem retarget_eq (q : B → Option V) (v : Option V) :
    D.retarget d test v = match D.outside v with
      | none => gate d test (D.resolve q v)
      | some j => some j := by
  cases v with
  | none => simp
  | some v =>
    rcases D.onto v with ⟨i,rfl⟩ | ⟨j,rfl⟩ <;> simp

variable (q : B → Option V)

theorem retarget_valid (j : B) (h : Escapes (D.retarget d test ∘ q) j) :
    Escapes (D.outside ∘ q) j := by
  induction h with
  | @exit j hj =>
    apply Escapes.exit
    rw [Function.comp_apply,D.retarget_eq d test q] at hj
    cases e : D.outside (q j) with
    | none => exact e
    | some k => rw [e] at hj; contradiction
  | @step j k hj _ ih =>
    rw [Function.comp_apply,D.retarget_eq d test q] at hj
    cases e : D.outside (q j) with
    | none => exact .exit e
    | some t =>
      rw [e] at hj
      have eq : t = k := Option.some.inj hj
      subst t
      exact .step e ih

theorem retarget_info (ok : D.OutsideOK q) (j : B) :
    (D.retarget d test ∘ q) j =
      match (D.outside ∘ q) j with
      | none => gate d test (D.resolve q (some (D.hi j)))
      | some i => some i := by
  rw [D.resolve_hi q ok]
  exact D.retarget_eq d test q _

theorem outside_step (ok : D.OutsideOK q) {j t : B}
    (hj : (D.outside ∘ q) j = some t) :
    D.resolve q (some (D.hi j)) = D.resolve q (some (D.hi t)) := by
  rw [D.resolve_hi q ok]
  change D.outside (q j) = some t at hj
  cases e : q j with
  | none => simp [e] at hj
  | some v =>
    rcases D.onto v with ⟨i,rfl⟩ | ⟨b,rfl⟩
    · simp [e] at hj
    · simp [e] at hj
      rw [hj]

/-- No rejected exit can occur on the path from the redirection target. -/
theorem accepted (h : ∀ j, Escapes (D.retarget d test ∘ q) j) :
    test (D.resolve q (some (D.hi d))) := by
  classical
  have ok : D.OutsideOK q := fun j => D.retarget_valid d test q j (h j)
  apply Classical.byContradiction
  intro hd
  suffices ∀ j, Escapes (D.retarget d test ∘ q) j → test (D.resolve q (some (D.hi j))) from
    hd (this d (h d))
  intro j hj
  induction hj with
  | @exit i hi =>
    rw [D.retarget_info d test q ok] at hi
    cases e : (D.outside ∘ q) i with
    | some k => rw [e] at hi; contradiction
    | none =>
      rw [e] at hi
      by_cases ht : test (D.resolve q (some (D.hi i)))
      · exact ht
      · simp [gate,ht] at hi
  | @step i j hi _ ih =>
    rw [D.retarget_info d test q ok] at hi
    cases e : (D.outside ∘ q) i with
    | some k =>
      rw [e] at hi
      have eq : k = j := Option.some.inj hi
      subst k
      rwa [D.outside_step q ok e]
    | none =>
      rw [e] at hi
      by_cases ht : test (D.resolve q (some (D.hi i)))
      · exact ht
      · simp [gate,ht] at hi
        exact (hd (hi.symm ▸ ih)).elim

theorem retarget_iff :
    (∀ j, Escapes (D.retarget d test ∘ q) j) ↔
      D.OutsideOK q ∧ test (D.resolve q (some (D.hi d))) := by
  classical
  constructor
  · exact fun h => ⟨fun j => D.retarget_valid d test q j (h j),D.accepted d test q h⟩
  rintro ⟨ok,good⟩
  have safe : Escapes (D.retarget d test ∘ q) d := by
    suffices ∀ i, Escapes (D.outside ∘ q) i → test (D.resolve q (some (D.hi i))) →
        Escapes (D.retarget d test ∘ q) i from this d (ok d) good
    intro i hi
    induction hi with
    | @exit i hi =>
      intro ht
      apply Escapes.exit
      rw [D.retarget_info d test q ok,hi]
      simp [gate,ht]
    | @step i j hi _ ih =>
      intro ht
      rw [D.outside_step q ok hi] at ht
      exact .step (by rw [D.retarget_info d test q ok,hi]) (ih ht)
  intro j
  have hj := ok j
  induction hj with
  | @exit j hj =>
    by_cases ht : test (D.resolve q (some (D.hi j)))
    · apply Escapes.exit
      rw [D.retarget_info d test q ok,hj]
      simp [gate,ht]
    · refine Escapes.step ?_ safe
      rw [D.retarget_info d test q ok,hj]
      simp [gate,ht]
  | @step i j hi _ ih =>
    exact .step (by rw [D.retarget_info d test q ok,hi]) ih

end Split

namespace Net
variable {A B V : Type} (G : Net V) (D : Split A B V) (d : B) (test : Option A → Prop)

noncomputable def redirect : Net B where
  labels j := G.labels (D.hi j)
  head j a := D.retarget d test (G.head (D.hi j) a)

theorem redirect_none {j : B} {a : Nat} (h : G.head (D.hi j) a = none) :
    (G.redirect D d test).head j a = Split.gate d test none := by
  simp [redirect,h]

theorem redirect_lo {j : B} {a : Nat} {i : A} (h : G.head (D.hi j) a = some (D.lo i)) :
    (G.redirect D d test).head j a = Split.gate d test (some i) := by
  simp [redirect,h]

theorem redirect_hi {j : B} {a : Nat} {i : B} (h : G.head (D.hi j) a = some (D.hi i)) :
    (G.redirect D d test).head j a = some i := by
  simp [redirect,h]

theorem redirect_valid (y : B → Nat) :
    (G.redirect D d test).Valid y ↔ (G.exterior D).Valid y ∧
      test (D.resolve (G.fixed D y) (some (D.hi d))) := by
  change ((_ : Prop) ∧ ∀ j, Escapes (D.retarget d test ∘ G.fixed D y) j) ↔ _
  rw [D.retarget_iff]
  exact and_assoc.symm

end Net
end Pivot
