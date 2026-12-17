module
public import BHPT.Model

@[expose] public section

namespace BHPT.AtomPrep.PinColor

variable {l r k : Nat}

abbrev Port (l r : Nat) := Sum (Fin l) (Fin r)
abbrev Line (l r : Nat) := Fin l×Fin r
abbrev Ink (l r k : Nat) := Line l r×Fin k

def left (e : Line l r) : Port l r := .inl e.1

def right (e : Line l r) : Port l r := .inr e.2

def touch (v : Port l r) (e : Line l r) : Prop := v=left e ∨ v=right e

instance touchDecidable (v : Port l r) (e : Line l r) : Decidable (touch v e) :=
  inferInstanceAs (Decidable (v=left e ∨ v=right e))

def GoodPair (e f : Ink l r k) : Prop :=
  ∀ v,touch v e.1→touch v f.1→ e.2≠f.2

def Good (E : List (Ink l r k)) : Prop := E.Pairwise GoodPair

theorem left_touch (e : Line l r) : touch (left e) e := .inl rfl

theorem right_touch (e : Line l r) : touch (right e) e := .inr rfl

theorem good_unique {E : List (Ink l r k)} (H : Good E) {e f : Ink l r k}
    (he : e∈E) (hf : f∈E) (v : Port l r)
    (a : touch v e.1) (b : touch v f.1) (s : e.2=f.2) : e=f := by
  induction E with
  | nil => cases he
  | cons t E ih =>
    have G := List.pairwise_cons.mp H
    rcases List.mem_cons.mp he with eh|em
    · rcases List.mem_cons.mp hf with fh|fm
      · exact eh.trans fh.symm
      · subst e
        exact False.elim (G.1 _ fm v a b s)
    · rcases List.mem_cons.mp hf with fh|fm
      · subst f
        exact False.elim (G.1 _ em v b a s.symm)
      · exact ih G.2 em fm

/-- Direct one of the two colors left-to-right and the other
right-to-left. In a proper coloring each port has at most one
out-neighbor in the two-color graph. -/
def arc (E : List (Ink l r k)) (a b : Fin k) (u v : Port l r) : Prop :=
  ∃ e∈E,(e.2=a ∧ u=left e.1 ∧ v=right e.1) ∨
       (e.2=b ∧ u=right e.1 ∧ v=left e.1)

theorem arc_det {E : List (Ink l r k)} (H : Good E) {a b : Fin k} {u v w : Port l r}
    (h : arc E a b u v) (q : arc E a b u w) : v=w := by
  obtain ⟨e,he,e'|e'⟩ := h <;> obtain ⟨f,hf,f'|f'⟩ := q
  · obtain ⟨c,rfl,rfl⟩ := e'
    obtain ⟨d,g,rfl⟩ := f'
    have eq := good_unique H he hf _ (left_touch e.1) (.inl g) (c.trans d.symm)
    rw [eq]
  · exact False.elim (Sum.inl_ne_inr (e'.2.1.symm.trans f'.2.1))
  · exact False.elim (Sum.inr_ne_inl (e'.2.1.symm.trans f'.2.1))
  · obtain ⟨c,rfl,rfl⟩ := e'
    obtain ⟨d,g,rfl⟩ := f'
    have eq := good_unique H he hf _ (right_touch e.1) (.inr g) (c.trans d.symm)
    rw [eq]

inductive Reaches (step : Port l r→Port l r→Prop) : Port l r→Port l r→Prop
  | same (x) : Reaches step x x
  | more {x y z} : step x y→Reaches step y z→Reaches step x z

theorem reach_from_sink {step : Port l r→Port l r→Prop} {x y : Port l r}
    (sink : ∀ z,¬step x z) (h : Reaches step x y) : x=y := by
  cases h with
  | same => rfl
  | more h _ => exact False.elim (sink _ h)

theorem reach_closed {step : Port l r→Port l r→Prop} {x u v : Port l r}
    (sink : ∀ z,¬step x z)
    (functional : ∀ {p q t},step p q→step p t→q=t) (e : step u v) :
    Reaches step u x ↔ Reaches step v x := by
  constructor
  · intro R
    cases R with
    | same => exact False.elim (sink _ e)
    | more g R =>
      have h := functional e g
      exact h ▸ R
  · exact Reaches.more e

def absent (E : List (Ink l r k)) (u : Port l r) (a : Fin k) : Prop :=
  ∀ e∈E,touch u e.1→e.2≠a

theorem left_sink {E : List (Ink l r k)} {x : Fin l} {a b : Fin k}
    (none : absent E (.inl x) a) : ∀ v,¬arc E a b (.inl x) v := by
  intro v A
  obtain ⟨e,he,h|h⟩ := A
  · exact none e he (.inl h.2.1) h.1
  · exact Sum.inl_ne_inr h.2.1

theorem right_sink {E : List (Ink l r k)} {y : Fin r} {a b : Fin k}
    (none : absent E (.inr y) b) : ∀ v,¬arc E a b (.inr y) v := by
  intro v A
  obtain ⟨e,he,h|h⟩ := A
  · exact Sum.inr_ne_inl h.2.1
  · exact none e he (.inr h.2.1) h.1

def isPair (a b c : Fin k) : Prop := c=a ∨ c=b

instance isPairDecidable (a b c : Fin k) : Decidable (isPair a b c) :=
  inferInstanceAs (Decidable (c=a ∨ c=b))

def swap (a b c : Fin k) : Fin k := if c=a then b else if c=b then a else c

theorem swap_of_outside {a b c : Fin k} (h : ¬isPair a b c) : swap a b c=c := by
  unfold swap
  rw [ite_eq_right (fun s => h (.inl s)),ite_eq_right (fun s => h (.inr s))]

theorem swap_left (a b : Fin k) : swap a b a=b := by
  unfold swap
  rw [ite_eq_left rfl]

theorem swap_right (a b : Fin k) : swap a b b=a := by
  by_cases e : b=a
  · subst b; exact swap_left a a
  · unfold swap; rw [ite_eq_right e,ite_eq_left rfl]

theorem swap_in (a b c : Fin k) (h : isPair a b c) : isPair a b (swap a b c) := by
  rcases h with rfl|rfl
  · exact .inr (swap_left _ _)
  · exact .inl (swap_right _ _)

theorem swap_swap (a b c : Fin k) : swap a b (swap a b c)=c := by
  by_cases z : isPair a b c
  · rcases z with rfl|rfl
    · rw [swap_left,swap_right]
    · rw [swap_right,swap_left]
  · rw [swap_of_outside z,swap_of_outside z]

theorem swap_inj (a b : Fin k) {c d : Fin k} (e : swap a b c=swap a b d) : c=d := by
  have h := congrArg (swap a b) e
  simpa only [swap_swap] using h

noncomputable def recolor (E : List (Ink l r k)) (a b : Fin k) (x : Fin l)
    (e : Ink l r k) : Ink l r k := by
  classical
  exact (e.1,if Reaches (arc E a b) (left e.1) (.inl x) then swap a b e.2 else e.2)

theorem recolor_active {E : List (Ink l r k)} {a b : Fin k} {x : Fin l} {e : Ink l r k}
    (h : Reaches (arc E a b) (left e.1) (.inl x)) :
    (recolor E a b x e).2=swap a b e.2 := by
  classical
  simp only [recolor,ite_eq_left h]

theorem recolor_inactive {E : List (Ink l r k)} {a b : Fin k} {x : Fin l} {e : Ink l r k}
    (h : ¬Reaches (arc E a b) (left e.1) (.inl x)) :
    (recolor E a b x e).2=e.2 := by
  classical
  simp only [recolor,ite_eq_right h]

theorem recolor_outside {E : List (Ink l r k)} {a b : Fin k} {x : Fin l} {e : Ink l r k}
    (h : ¬isPair a b e.2) : (recolor E a b x e).2=e.2 := by
  classical
  by_cases h' : Reaches (arc E a b) (left e.1) (.inl x)
  · rw [recolor_active h',swap_of_outside h]
  · exact recolor_inactive h'

theorem recolor_pair {E : List (Ink l r k)} {a b : Fin k} {x : Fin l} {e : Ink l r k}
    (h : isPair a b e.2) : isPair a b (recolor E a b x e).2 := by
  classical
  by_cases h' : Reaches (arc E a b) (left e.1) (.inl x)
  · rw [recolor_active h']; exact swap_in _ _ _ h
  · rw [recolor_inactive h']; exact h

theorem recolor_by_port {E : List (Ink l r k)} (H : Good E) {a b : Fin k} {x : Fin l}
    (none : absent E (.inl x) a) {e : Ink l r k} (he : e∈E) (c : isPair a b e.2)
    {u : Port l r} (hu : touch u e.1) :
    Reaches (arc E a b) (left e.1) (.inl x) ↔ Reaches (arc E a b) u (.inl x) := by
  rcases hu with rfl|rfl
  · exact Iff.rfl
  · rcases c with c|c
    · exact reach_closed (left_sink none) (arc_det H) (⟨e,he,.inl ⟨c,rfl,rfl⟩⟩ : arc E a b (left e.1) (right e.1))
    · exact (reach_closed (left_sink none) (arc_det H) (⟨e,he,.inr ⟨c,rfl,rfl⟩⟩ : arc E a b (right e.1) (left e.1))).symm

theorem recolor_good {E : List (Ink l r k)} (H : Good E) {a b : Fin k} {x : Fin l}
    (none : absent E (.inl x) a) : Good (E.map (recolor E a b x)) := by
  classical
  apply List.pairwise_map.mpr
  apply H.imp_of_mem
  intro e f he hf old u eu fu col
  change touch u e.1 at eu
  change touch u f.1 at fu
  have old := old u eu fu
  by_cases eP : isPair a b e.2 <;> by_cases fP : isPair a b f.2
  · have e' := recolor_by_port H none he eP eu
    have f' := recolor_by_port H none hf fP fu
    by_cases R : Reaches (arc E a b) u (.inl x)
    · rw [recolor_active (e'.mpr R),recolor_active (f'.mpr R)] at col
      exact old (swap_inj _ _ col)
    · rw [recolor_inactive (fun h => R (e'.mp h)),recolor_inactive (fun h => R (f'.mp h))] at col
      exact old col
  · rw [recolor_outside fP] at col
    exact fP (col ▸ recolor_pair eP)
  · rw [recolor_outside eP] at col
    exact eP (col.symm ▸ recolor_pair fP)
  · rw [recolor_outside eP,recolor_outside fP] at col
    exact old col

theorem recolor_frees_left {E : List (Ink l r k)} {a b : Fin k} {x : Fin l}
    (none : absent E (.inl x) a) :
    absent (E.map (recolor E a b x)) (.inl x) b := by
  intro e he hx eq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  change touch (.inl x) f.1 at hx
  have h : left f.1=(.inl x : Port l r) := by
    rcases hx with h|h
    · exact h.symm
    · exact False.elim (Sum.inl_ne_inr h)
  have r : Reaches (arc E a b) (left f.1) (.inl x) := by rw [h]; exact .same _
  rw [recolor_active r] at eq
  have obs := swap_inj a b (c := f.2) (d := a) (eq.trans (by simp [swap]))
  exact none f hf hx obs

theorem recolor_frees_right {E : List (Ink l r k)} (H : Good E) {a b : Fin k} {x : Fin l} {y : Fin r}
    (none : absent E (.inl x) a) (none' : absent E (.inr y) b) :
    absent (E.map (recolor E a b x)) (.inr y) b := by
  intro e he hy eq
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  change touch (.inr y) f.1 at hy
  by_cases P : isPair a b f.2
  · have h := recolor_by_port H none hf P hy
    have nc : ¬Reaches (arc E a b) (.inr y) (.inl x) :=
      fun h => Sum.inr_ne_inl (reach_from_sink (right_sink none') h)
    rw [recolor_inactive (fun q => nc (h.mp q))] at eq
    exact none' f hf hy eq
  · rw [recolor_outside P] at eq
    exact P (.inr eq)

end BHPT.AtomPrep.PinColor
