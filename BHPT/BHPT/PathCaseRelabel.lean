module
public import BHPT.PinUniformCouple
public import BHPT.PinUniformWidth
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! The Stage-C permutation is one draw without replacement.
A transposition width for completed pair tests becomes a conditional
width for the same, not independently redrawn, suffix experiment. -/

namespace BHPT.PathCase.Relabel

open AtomPrep.PinSample BHPT.Coins

variable {α : Type} [DecidableEq α]

def changedPair (u v : α) (p : α × α) : α × α :=
  (exchange u v p.1,exchange u v p.2)

def contains (x : α) (p : α × α) : Bool := decide (x=p.1 ∨ x=p.2)

theorem paired_edits (W : List (α × α)) (f : α × α → Bool) (u v : α) :
    edits W f (fun p => f (changedPair u v p))
      ≤ W.countP (contains u)+W.countP (contains v) := by
  induction W with
  | nil => simp [edits]
  | cons p W ih =>
    have fixed (hu : ¬(u = p.1 ∨ u=p.2)) (hv : ¬(v=p.1 ∨ v=p.2)) :
        changedPair u v p = p := by
      have h₁ : p.1≠u := fun h => hu (.inl h.symm)
      have h₂ : p.1≠v := fun h => hv (.inl h.symm)
      have h₃ : p.2≠u := fun h => hu (.inr h.symm)
      have h₄ : p.2≠v := fun h => hv (.inr h.symm)
      exact Prod.ext (exchange_fixed h₁ h₂) (exchange_fixed h₃ h₄)
    by_cases h : u=p.1 ∨ u=p.2 <;> by_cases k : v=p.1 ∨ v=p.2
    · have d : ((if f p != f (changedPair u v p) then 1 else 0) : Nat) ≤ 1 := by split <;> omega
      simp only [edits,List.countP_cons,contains,decide_eq_true h,decide_eq_true k,ite_true] at ih ⊢
      omega
    · have d : ((if f p != f (changedPair u v p) then 1 else 0) : Nat) ≤ 1 := by split <;> omega
      simp only [edits,List.countP_cons,contains,decide_eq_true h,decide_eq_false k,
        Bool.false_eq_true,ite_false,ite_true] at ih ⊢
      omega
    · have d : ((if f p != f (changedPair u v p) then 1 else 0) : Nat) ≤ 1 := by split <;> omega
      simp only [edits,List.countP_cons,contains,decide_eq_false h,decide_eq_true k,
        Bool.false_eq_true,ite_false,ite_true] at ih ⊢
      omega
    · simp only [edits,List.countP_cons,contains]
      simp only [fixed h k,decide_eq_false h,decide_eq_false k,
        Bool.false_eq_true,ite_false,bne_self_eq_false,Nat.add_zero]
      exact ih

/-- Exact movement budget for one true label transposition. Applies
to an index test or a repeated original anchor pair table. -/
theorem paired_count_width (W : List (α × α)) (f : α × α → Bool) (u v : α) :
    let z := W.countP (contains u)+W.countP (contains v)
    let x := W.countP f
    let y := (W.map (changedPair u v)).countP f
    x≤y+z ∧ y≤x+z := by
  dsimp only
  rw [List.countP_map]
  have e := paired_edits W f u v
  have e₁ := countP_compare W f (f ∘ changedPair u v)
  have e₂ := countP_compare W (f ∘ changedPair u v) f
  rw [edits_comm] at e₂
  exact ⟨Nat.le_trans e₁ (Nat.add_le_add_left e _),Nat.le_trans e₂ (Nat.add_le_add_left e _)⟩

def Width (A : List α) (n : Nat) (f : List α → Rat) (d : Rat) : Prop :=
  ∀ X, X.length=n → X.Nodup → X⊆A → ∀ u∈A, ∀ v∈A,
    Close (f X) (f (X.map (exchange u v))) d

theorem prefix_fixed (P : List α) {u v : α} (pu : u∉P) (pv : v∉P) :
    P.map (exchange u v) = P := by
  calc
    _ = P.map id := by
      apply List.map_congr_left
      intro x hx
      exact exchange_fixed (fun e => pu (e ▸ hx)) (fun e => pv (e ▸ hx))
    _ = P := List.map_id P

def nextMean (A P : List α) (r : Nat) (f : List α → Rat) (u : α) : Rat :=
  takeMean (A.erase u) r (fun L => f (P++u::L))

/-- Conditional-width lemma for a general paired-position statistic.
The current outcome differs by a transposition of two actual labels,
and the fixed prefix is identical in both branches. -/
theorem next_width (P A whole : List α) (r : Nat) (f : List α → Rat) (d : Rat)
    (pd : P.Nodup) (ad : A.Nodup) (pre : P⊆whole) (available : A⊆whole)
    (apart : ∀ a∈A,a∉P) (fit : r+1≤A.length)
    (w : Width whole (P.length+(r+1)) f d)
    {u v : α} (hu : u∈A) (hv : v∈A) :
    Close (nextMean A P r f u) (nextMean A P r f v) d := by
  unfold nextMean
  rw [uniform_suffix_exchange ad hu hv]
  let U := A.erase u
  let ff := fun X => f (P++u::X)
  let gg := fun (X : List α) => f (P++v::X.map (exchange u v))
  change Close (takeMean U r ff) (takeMean U r gg) d
  have ud : U.Nodup := ad.erase _
  have cap : r≤U.length := by
    dsimp only [U]
    rw [List.length_erase_of_mem hu]
    omega
  have point (X : List α) (len : X.length=r) (nd : X.Nodup) (sub : X⊆U) :
      Close (ff X) (gg X) d := by
    have n : (u::X).Nodup := List.nodup_cons.mpr ⟨fun h => ad.not_mem_erase (sub h),nd⟩
    have xA : u::X⊆A := by
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · exact e.symm ▸ hu
      · exact List.mem_of_mem_erase (sub e)
    have z : (P++u::X).Nodup := List.nodup_append.mpr ⟨pd,n,fun x hx y hy eq =>
      apart y (xA hy) (eq ▸ hx)⟩
    have incl : P++u::X⊆whole := fun _ hx =>
      (List.mem_append.mp hx).elim (fun k => pre k) (fun k => available (xA k))
    have e := w (P++u::X) (by simp [len]) z incl u (available hu) v (available hv)
    rw [List.map_append,List.map_cons,exchange_left,prefix_fixed P (apart u hu) (apart v hv)] at e
    exact e
  have p := uniform_mono ud cap (f := ff) (g := fun X => gg X+d)
    (fun X le nd sub => (point X le nd sub).1)
  have q := uniform_mono ud cap (f := gg) (g := fun X => ff X+d)
    (fun X le nd sub => (point X le nd sub).2)
  rw [uniform_add,uniform_const] at p q
  exact ⟨p,q⟩

end BHPT.PathCase.Relabel
