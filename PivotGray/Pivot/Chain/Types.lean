module
public import Pivot.Chain.Ring
public import Pivot.Chain.Schedule

/-!
# The two exceptional row types

In Lemma 4.3 the first exceptional type has just two first-coordinate
choices above a bare odd path. The second admits no forward jump
and has no repeated interior right step. Its extra states lie in
one horizontal clique at the right position. The extra first-step
copy for type F follows from `Scene.not_binary` and `Ring.wide_copy`.
-/
@[expose] public section
namespace Pivot
namespace Ring
open Line Defects
variable {k : Nat} (P : Ring k)

def Usable (a : Nat) := a ∈ P.G.labels 0 ∧ P.G.head 0 a ≠ some 0

def ray (e : Nat) := Chain.set P.c (Fin.last k) e
def rayTail (e : Nat) := P.ray e ∘ Fin.succ
def K (e : Nat) (x : State (k+1)) :=
  P.G.Valid x ∧ ∀ i : Fin (k+1), i.val > 0 → x i = P.ray e i

def ExtraFirst (b : Nat) := b ≠ P.a ∧ Exit P.G 0 b
def LastExit (e : Nat) := Exit P.G (Fin.last k) e

structure TypeA (b : Nat) : Prop where
  extra : P.ExtraFirst b
  two : ∀ d, Exit P.G 0 d → d = P.a ∨ d = b
  only : onlyFirst P.G
  bare : P.base.Bare
  odd : k % 2 = 0

structure TypeF (e : Nat) : Prop where
  terminal : P.LastExit e
  unique : ∀ j, P.LastExit j → j = e
  single : ∀ b, Exit P.G 0 b → b = P.a
  no_internal : ¬ InternalExit P.G
  no_jump : ¬ HasJump P.G
  simple : ∀ i : Fin (k+1), i.val > 0 → i.val < k →
    ∀ b ∈ P.G.labels i, P.G.head i b = rightHead i → b = P.c i

def Fault : Kind → Prop
  | .A b => P.TypeA b
  | .F e => P.TypeF e

def Active : Kind → Prop
  | .A b => P.ExtraFirst b
  | .F e => P.LastExit e

def Block : Kind → State (k+1) → Prop
  | .A b => P.Sheet b
  | .F e => P.K e

theorem fault_active {κ : Kind} (h : P.Fault κ) : P.Active κ := by
  cases κ with
  | A => exact h.extra
  | F => exact h.terminal

theorem active_fault {ι κ : Kind} (a : P.Active ι) (h : P.Fault κ) : ι = κ := by
  cases ι with
  | A b =>
    cases κ with
    | A d => exact congrArg Kind.A ((h.two _ a.2).resolve_left a.1)
    | F => exact (a.1 (h.single _ a.2)).elim
  | F e =>
    cases κ with
    | A =>
      have he := h.only _ _ a
      have hk := P.size
      simp only [Fin.val_last] at he
      omega
    | F => exact congrArg Kind.F (h.unique _ a)

noncomputable def kind : Option Kind := by
  classical
  exact if h : ∃ κ, P.Fault κ then some (Classical.choose h) else none

theorem kind_eq {κ : Kind} : P.kind = some κ ↔ P.Fault κ := by
  classical
  unfold kind
  split
  · rename_i h
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ Classical.choose_spec h
    · intro hf
      exact congrArg some (P.active_fault (P.fault_active (Classical.choose_spec h)) hf)
  · rename_i h
    exact ⟨by intro; contradiction,fun f => (h ⟨κ,f⟩).elim⟩

theorem kind_none : P.kind = none ↔ ∀ κ, ¬ P.Fault κ := by
  constructor
  · intro n κ f
    rw [P.kind_eq.mpr f] at n
    contradiction
  · intro h
    cases e : P.kind with
    | none => rfl
    | some κ => exact (h κ (P.kind_eq.mp e)).elim

theorem block_valid {κ : Kind} {x : State (k+1)} (h : P.Block κ x) : P.G.Valid x := by
  cases κ <;> exact h.1

theorem c_mem (i : Fin (k+1)) : P.c i ∈ P.G.labels i := by
  by_cases h : i.val < k
  · exact (P.forward _ (by omega)).1
  · exact (P.closing _ (by omega)).1

@[simp] theorem ray_last (e : Nat) : P.ray e (Fin.last k) = e := Chain.set_self _ _ _

theorem ray_before (e : Nat) (i : Fin (k+1)) (hi : i.val < k) :
    P.ray e i = P.c i :=
  Chain.set_other _ (fun eq => by subst i; simp at hi) _

theorem ray_valid {e b : Nat} (he : P.LastExit e) (hb : P.Usable b) :
    P.G.Valid (addFirst b (P.rayTail e)) := by
  let x := addFirst b (P.rayTail e)
  have eq : ∀ i : Fin (k+1), i.val > 0 → x i = P.ray e i := by
    intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => exact addFirst_succ _ _ i
  have term : ∀ i : Fin (k+1), 0 < i.val → Escapes (P.G.parent x) i := by
    suffices ∀ d, ∀ i : Fin (k+1), k - i.val ≤ d → 0 < i.val → Escapes (P.G.parent x) i from
      fun i hi => this k i (by omega) hi
    intro d
    induction d with
    | zero =>
      intro i hi h
      have ei : i = Fin.last k := Fin.ext (by simp; omega)
      subst i
      exact .exit (by simp [Net.parent,eq _ h,he.2])
    | succ d ih =>
      intro i hi h
      by_cases last : i = Fin.last k
      · subst i; exact .exit (by simp [Net.parent,eq _ h,he.2])
      have lt : i.val < k := by
        have : (Fin.last k).val = k := rfl
        omega
      have fw := (P.forward i (by omega)).2
      let j : Fin (k+1) := ⟨i.val+1,by omega⟩
      refine Escapes.step (j := j) ?_ (ih j (by simp [j]; omega) (by simp [j]))
      simp [Net.parent,eq i h,P.ray_before e i lt,fw,rightHead,lt,j]
  constructor
  · intro i
    by_cases h : i.val > 0
    · change x i ∈ _
      rw [eq i h]
      by_cases e : i.val < k
      · rw [P.ray_before _ _ e]; exact P.c_mem i
      · have ht : i = Fin.last k := Fin.ext (by simp; omega)
        subst i; rw [ray_last]; exact he.1
    · have ei : i = 0 := Fin.ext (show i.val = 0 by omega)
      subst i; rw [addFirst_zero]; exact hb.1
  · intro i
    by_cases h : i.val > 0
    · exact term _ h
    · have ei : i = 0 := Fin.ext (show i.val = 0 by omega)
      subst i
      cases e0 : P.G.head 0 b with
      | none => exact .exit (by simp [Net.parent,e0])
      | some j =>
        have hj : j ≠ 0 := fun eq => hb.2 (by rw [e0,eq])
        exact .step (j := j) (by simp [Net.parent,e0]) (term j (by omega))

theorem horizontal {e : Nat} (he : P.LastExit e) (x : State (k+1)) :
    P.K e x ↔ ∃ b, P.Usable b ∧ addFirst b (P.rayTail e) = x := by
  constructor
  · rintro ⟨hx,eq⟩
    refine ⟨x 0,⟨hx.1 0,cannot_loop P.G hx 0⟩,?_⟩
    have ht : P.rayTail e = x ∘ Fin.succ := by
      funext i
      exact (eq i.succ (by simp)).symm
    rw [ht,addFirst_eta]
  · rintro ⟨b,hb,rfl⟩
    refine ⟨P.ray_valid he hb,?_⟩
    intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i => exact addFirst_succ _ _ _

theorem horizontal_path {e : Nat} (he : P.LastExit e) {x z : State (k+1)}
    (hx : P.K e x) (hz : P.K e z) (ne : x ≠ z) : Hamilton (P.K e) Flip x z := by
  obtain ⟨a,ha,rfl⟩ := (P.horizontal he _).mp hx
  obtain ⟨b,hb,rfl⟩ := (P.horizontal he _).mp hz
  obtain ⟨xs,_,mem⟩ := nodupSelect (P.G.labels 0) (fun u => P.G.head 0 u ≠ some 0)
  have path := clique xs ((mem _).mpr ha) ((mem _).mpr hb)
    (fun h => ne (by rw [h]))
  apply path.map (fun u => addFirst u (P.rayTail e))
  · exact fun _ _ _ _ h => (addFirst_inj h).1
  · exact fun _ _ _ _ h => first_flip _ h
  · intro y
    rw [P.horizontal he]
    simp only [mem,Usable]

theorem exit_of_only (only : onlyFirst P.G) {x : State (k+1)} (hx : P.G.Valid x) :
    Exit P.G 0 (x 0) := by
  have ex : ∀ i, Escapes (P.G.parent x) i → ∃ j, Exit P.G j (x j) := by
    intro i hi
    induction hi with
    | @exit j h => exact ⟨j,hx.1 j,h⟩
    | step _ _ ih => exact ih
  obtain ⟨i,hi⟩ := ex 0 (hx.2 0)
  have e : i = 0 := Fin.ext (only _ _ hi)
  subst i; exact hi

theorem twin_paths (h : H k) {b : Nat} (bad : P.TypeA b) :
    Detour.Twin (fun x => P.G.Valid x ∧ ¬ P.Sheet b x) (P.Sheet b) Flip
      P.l P.E (addFirst b P.L) (addFirst b P.R) := by
  have fs : ∀ x, (P.G.Valid x ∧ ¬ P.Sheet b x) ↔
      ∃ y, P.B.Valid y ∧ addFirst P.a y = x := by
    intro x
    rw [← P.sheet_iff P.exit_a]
    constructor
    · rintro ⟨hx,no⟩
      exact ⟨hx,(bad.two _ (P.exit_of_only bad.only hx)).resolve_right
        (fun e => no ⟨hx,e⟩)⟩
    · rintro ⟨hx,e⟩
      exact ⟨hx,fun z => bad.extra.1 (z.2.symm.trans e)⟩
  have hp : Hamilton P.B.Valid Flip P.L P.R := h P.base
  have t := Detour.Twin.ofCopies hp P.ports_ne (addFirst P.a) (addFirst b)
    (fun _ _ _ _ e => (addFirst_inj e).2) (fun _ _ _ _ e => (addFirst_inj e).2)
    (fun _ _ _ _ e => rest_flip _ e) (fun _ _ _ _ e => rest_flip _ e)
    fs (P.sheet_iff bad.extra.2) (fun x _ => first_flip x (Ne.symm bad.extra.1)) Flip.symm
  rwa [P.left_eq,P.break_eq] at t

/-- In a line without forward jumps a closed initial interval must
contain an exit. -/
theorem exit_or_step (nj : ¬ HasJump P.G) {x : State (k+1)} (hx : P.G.Valid x)
    (i : Fin (k+1)) (no : ∀ j : Fin (k+1), j.val ≤ i.val → ¬ Exit P.G j (x j)) :
    i.val < k ∧ P.G.head i (x i) = rightHead i := by
  obtain ⟨t,h⟩ : ∃ t, P.G.head i (x i) = some t := by
    cases e : P.G.head i (x i) with
    | none => exact (no i (Nat.le_refl _) ⟨hx.1 i,e⟩).elim
    | some t => exact ⟨t,rfl⟩
  have bound : t.val ≤ i.val + 1 :=
    Nat.le_of_not_lt fun lt => nj ⟨i,t,lt,x i,hx.1 _,h⟩
  have lt : i.val < t.val := by
    apply Classical.byContradiction
    intro back
    suffices ∀ j, Escapes (P.G.parent x) j → j.val ≤ i.val → False from
      this i (hx.2 i) (Nat.le_refl _)
    intro j hj
    induction hj with
    | @exit j e => exact fun l => no j l ⟨hx.1 j,e⟩
    | @step j v e _ ih =>
      intro le
      have bd : v.val ≤ j.val + 1 :=
        Nat.le_of_not_lt fun l => nj ⟨j,v,l,x j,hx.1 _,e⟩
      apply ih
      by_cases eq : j = i
      · subst j
        have ev : v = t := Option.some.inj (e.symm.trans h)
        subst v; omega
      · omega
  refine ⟨by omega,?_⟩
  rw [h]
  simp [rightHead,show i.val < k by omega,Fin.ext_iff]
  omega

theorem outside_clique {e : Nat} (bad : P.TypeF e) {x : State (k+1)}
    (hx : P.G.Valid x) (away : x 0 ≠ P.a) : P.K e x := by
  have no : ∀ j : Fin (k+1), j.val < k → ¬ Exit P.G j (x j) := by
    intro j hj ex
    by_cases z : j.val = 0
    · have eq : j = 0 := Fin.ext z
      subst j
      exact away (bad.single _ ex)
    · exact bad.no_internal ⟨j,by omega,by omega,x j,ex⟩
  refine ⟨hx,?_⟩
  intro i hi
  by_cases h : i.val < k
  · have step := P.exit_or_step bad.no_jump hx i (fun j le => no j (by omega))
    rw [P.ray_before _ _ h]
    exact bad.simple i hi h _ (hx.1 i) step.2
  · have eq : i = Fin.last k := Fin.ext (show i.val = k by omega)
    subst i
    rw [P.ray_last]
    apply bad.unique
    apply Classical.byContradiction
    intro missed
    have step := P.exit_or_step bad.no_jump hx (Fin.last k) (by
      intro j _
      by_cases last : j = Fin.last k
      · subst j; exact missed
      · have : (Fin.last k).val = k := rfl
        exact no _ (by omega))
    simpa using step.1

end Ring
end Pivot
