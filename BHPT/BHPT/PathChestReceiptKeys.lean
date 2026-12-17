module
public import BHPT.PathChestRoundStock
public import BHPT.PathCaseFinish

@[expose] public section

namespace BHPT.PathCase.StageG
variable {b j r g n t W N k : Nat} {L : SideLayout b}
  {G H : Graph (hostOrder b)} {S : List (Fin j × Fin b)}
  {M : Fin j → List (Fin (hostOrder b))} {J : FProgram (hostOrder b) g n}

/-! A key is fixed at E. The short keys use the host pair index,
and the long keys use the original J1 request (not its later
position in a paid list). The two guest classes are disjoint. -/

abbrev KeyE (b j n : Nat) := (Fin j × Fin b) ⊕ Fin n

def ownerE (J : FProgram (hostOrder b) g n) : KeyE b j n → Fin j ⊕ Fin g
  | .inl a => .inl a.1
  | .inr i => .inr (J.guest i)

def blockedE (J : FProgram (hostOrder b) g n)
    (M : Fin j → List (Fin (hostOrder b))) :
    KeyE b j n → Fin (hostOrder b) → Prop
  | .inl a,x => x ∈ M a.1
  | .inr i,x => J.free (J.guest i) x = false

variable (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns)

/-- Membership in the two disjoint families of actual payments. -/
def newSite (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns) :
    KeyE b j n → Fin (hostOrder b) → Prop
  | .inl a,x => ∃ h : q.terminal.Task, h.val = a ∧ (R.part h).interior x
  | .inr i,x => ∃ f ∈ q.complete.paid, f.id = i ∧ f.trace.interior x

def newEdge (q : J.FReceipt G L S M) (R : q.terminal.PaidRuns) :
    KeyE b j n → Edge (hostOrder b) → Prop
  | .inl a,e => ∃ h : q.terminal.Task, h.val = a ∧ e ∈ (R.part h).edges
  | .inr i,e => ∃ f ∈ q.complete.paid, f.id = i ∧ e ∈ f.trace.edges

theorem newSite_fresh {a : KeyE b j n} {x : Fin (hostOrder b)}
    (h : newSite q R a x) : ¬blockedE J M a x := by
  cases a with
  | inl u =>
    obtain ⟨t,rfl,hit⟩ := h
    have e := R.fresh t x hit
    rw [q.kept] at e
    exact e
  | inr i =>
    obtain ⟨f,_,rfl,hit⟩ := h
    exact fun hx => Bool.noConfusion ((f.beforeFree x hit).symm.trans hx)

theorem listed_rel {α : Type} {A : α → α → Prop} {U : List α}
    (p : U.Pairwise A) {a b : α} (ha : a∈U) (hb : b∈U) :
    a=b ∨ A a b ∨ A b a := by
  induction U with
  | nil => cases ha
  | cons c U ih =>
    have d := List.pairwise_cons.mp p
    rcases List.mem_cons.mp ha with rfl|ga <;> rcases List.mem_cons.mp hb with hb|gb
    · exact .inl hb.symm
    · exact .inr (.inl (d.1 _ gb))
    · subst b; exact .inr (.inr (d.1 _ ga))
    · exact ih d.2 ga gb

end BHPT.PathCase.StageG
