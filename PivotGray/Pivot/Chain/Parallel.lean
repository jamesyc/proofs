module
public import Pivot.Chain.Replacement

/-!
# Parallel arcs in an augmented line

The line theorem only needs to be proved for one copy of each
nonbaseline head.  We erase a single redundant label, construct
a lift of every transition between reduced states, and use the fact
that one prescribed endpoint is never copied.
-/
@[expose] public section
namespace Pivot
namespace Chain

variable {n : Nat} (C : Chain n)

/-- A nondesignated label that has another copy with the same head. -/
def Redundant (i : Fin n) (b : Nat) : Prop :=
  b ∈ C.labels i ∧ b ≠ C.left i ∧ b ≠ C.right i ∧
    ∃ a, a ∈ C.labels i ∧ a ≠ b ∧ C.head i a = C.head i b

/-- Baseline labels are retained even on a singleton line, where
the two distinguished exits have the same head. -/
def Simple : Prop := ∀ i b, ¬ C.Redundant i b

/-- Delete a single nondesignated choice. -/
def erase (i : Fin n) (b : Nat) (hl : b ≠ C.left i) (hr : b ≠ C.right i) : Chain n where
  labels j := if j = i then (C.labels j).filter (· != b) else C.labels j
  head := C.head
  left := C.left
  right := C.right
  left_mem j := by
    split
    · subst j
      simp [C.left_mem i, Ne.symm hl]
    · exact C.left_mem j
  right_mem j := by
    split
    · subst j
      simp [C.right_mem i, Ne.symm hr]
    · exact C.right_mem j
  diff := C.diff
  head_left := C.head_left
  head_right := C.head_right

theorem mem_erase {i : Fin n} {b : Nat} {hl hr} (j : Fin n) (a : Nat) :
    a ∈ (C.erase i b hl hr).labels j ↔ a ∈ C.labels j ∧ (j = i → a ≠ b) := by
  by_cases h : j = i <;> simp [erase, h]

theorem valid_erase {i : Fin n} {b : Nat} {hl hr} (p : Fin n → Nat) :
    (C.erase i b hl hr).Valid p ↔ C.Valid p ∧ p i ≠ b := by
  constructor
  · rintro ⟨hm, ht⟩
    refine ⟨⟨fun j => ((C.mem_erase j _).mp (hm j)).1, ht⟩, ?_⟩
    exact ((C.mem_erase i _).mp (hm i)).2 rfl
  · rintro ⟨⟨hm, ht⟩, hne⟩
    refine ⟨fun j => (C.mem_erase j _).mpr ⟨hm j, ?_⟩, ht⟩
    intro h
    subst j
    exact hne

/-- Set one coordinate to a specified label. -/
def set (p : Fin n → Nat) (i : Fin n) (b : Nat) (j : Fin n) :=
  if j = i then b else p j

@[simp] theorem set_self (p : Fin n → Nat) (i : Fin n) (b : Nat) :
    set p i b i = b := by simp [set]

theorem set_other (p : Fin n → Nat) {i j : Fin n} (h : j ≠ i) (b : Nat) :
    set p i b j = p j := by simp [set, h]

theorem set_twice (p : Fin n → Nat) (i : Fin n) (a : Nat) :
    set (set p i a) i (p i) = p := by
  funext j
  by_cases he : j = i <;> simp [set, he]

theorem valid_set {p : Fin n → Nat} (hp : C.Valid p)
    {i : Fin n} {b : Nat} (hb : b ∈ C.labels i) (he : C.head i b = C.head i (p i)) :
    C.Valid (set p i b) := by
  have hm : C.parent (set p i b) = C.parent p := by
    funext j
    by_cases h : j = i
    · subst j
      simpa [parent] using he
    · simp [parent, set_other _ h]
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst j
      simpa
    · rw [set_other _ h]; exact hp.1 j
  · rw [hm]; exact hp.2

/-- The one- or two-point fibre of a reduced state. -/
def copies (i : Fin n) (a b : Nat) (p q : Fin n → Nat) : Prop :=
  q = p ∨ (p i = a ∧ q = set p i b)

theorem copy_unique {i : Fin n} {a b : Nat} {p q x : Fin n → Nat}
    (hp : p i ≠ b) (hq : q i ≠ b) (px : copies i a b p x) (qx : copies i a b q x) :
    p = q := by
  rcases px with rfl | ⟨pa,rfl⟩ <;> rcases qx with h | ⟨qa,h⟩
  · exact h
  · exact False.elim (hp (by rw [h,set_self]))
  · exact False.elim (hq (by rw [← h,set_self]))
  · funext j
    by_cases hj : j = i
    · subst j
      exact pa.trans qa.symm
    · simpa only [set_other _ hj] using congrFun h j

theorem copy_row {i : Fin n} {a b : Nat} {p x : Fin n → Nat}
    (hp : p i ≠ b) (hx : copies i a b p x) :
    ∃ y, copies i a b p y ∧ Hamilton (copies i a b p) Flip x y := by
  by_cases ha : p i = a
  · let q := set p i b
    have hq : q i = b := set_self p i b
    have h : Flip p q := ⟨i, by rw [hq]; exact hp,
      fun j hj => (set_other p hj b).symm⟩
    have path : Hamilton (copies i a b p) Flip p q := by
      refine ⟨[p,q], by simp [h.ne], ?_, ⟨h,True.intro⟩, rfl,rfl⟩
      intro y
      simp [copies,ha,q]
    rcases hx with rfl | ⟨_,rfl⟩
    · exact ⟨q,.inr ⟨ha,rfl⟩,path⟩
    · exact ⟨p,.inl rfl,path.rev Flip.symm⟩
  · have hx' : x = p := by simpa [copies,ha] using hx
    subst x
    exact ⟨p,.inl rfl,(Hamilton.singleton p Flip).congr (fun z => by simp [copies,ha])⟩

theorem copy_next {i : Fin n} {a b : Nat} {p q x : Fin n → Nat}
    (hq : q i ≠ b) (pq : Flip p q) (hx : copies i a b p x) :
    ∃ y, copies i a b q y ∧ Flip x y := by
  rcases hx with rfl | ⟨ha,rfl⟩
  · exact ⟨q,.inl rfl,pq⟩
  obtain ⟨j,hne,rest⟩ := pq
  by_cases he : j = i
  · subst j
    exact ⟨q,.inl rfl,i,by rw [set_self]; exact Ne.symm hq,
      fun k hk => (set_other p hk b).trans (rest k hk)⟩
  · have qa := (rest i (Ne.symm he)).symm.trans ha
    refine ⟨set q i b,.inr ⟨qa,rfl⟩,j,?_,?_⟩
    · rw [set_other p he, set_other q he]
      exact hne
    · intro k hk
      by_cases hi : k = i
      · subst k; simp
      · rw [set_other p hi, set_other q hi]; exact rest k hk

/-- Restore one parallel arc to the line, preserving both prescribed ends. -/
theorem restore {i : Fin n} {a b : Nat} {hl hr}
    (ha : a ∈ C.labels i) (hb : b ∈ C.labels i) (hne : a ≠ b)
    (he : C.head i a = C.head i b)
    (h : Hamilton (C.erase i b hl hr).Valid Flip C.left C.right) :
    Hamilton C.Valid Flip C.left C.right := by
  let D := C.erase i b hl hr
  have hom : Fibre.Expansion D.Valid Flip (copies i a b) Flip := by
    refine ⟨?_,?_,?_⟩
    · intro p hp q hq x px qx
      exact copy_unique ((C.valid_erase p).mp hp).2 ((C.valid_erase q).mp hq).2 px qx
    · intro p hp x hx
      exact copy_row ((C.valid_erase p).mp hp).2 hx
    · intro p hp q hq h' x hx
      exact copy_next ((C.valid_erase q).mp hq).2 h' hx
  have one : (∀ z, copies i a b C.left z → z = C.left) ∨
      (∀ z, copies i a b C.right z → z = C.right) := by
    by_cases hleft : C.left i = a
    · have hright : C.right i ≠ a := fun h' => C.diff i (hleft.trans h'.symm)
      exact Or.inr (fun z hz => by simpa [copies,hright] using hz)
    · exact Or.inl (fun z hz => by simpa [copies,hleft] using hz)
  have path := hom.ends h Flip.symm Flip.symm (.inl rfl) (.inl rfl) one
  apply path.congr
  intro z
  constructor
  · rintro ⟨p,hp,hz⟩
    have pv := ((C.valid_erase p).mp hp).1
    rcases hz with rfl | ⟨pa,rfl⟩
    · exact pv
    · exact C.valid_set pv hb (by rw [pa,he])
  · intro hz
    by_cases hzb : z i = b
    · have pv := C.valid_set hz ha (by rw [hzb,he])
      exact ⟨set z i a,(C.valid_erase _).mpr ⟨pv,by simp [hne]⟩,
        .inr ⟨set_self _ _ _,by rw [← hzb]; exact (set_twice z i a).symm⟩⟩
    · exact ⟨z,(C.valid_erase _).mpr ⟨hz,hzb⟩,.inl rfl⟩

private theorem simple_reduction_aux
    (simple : ∀ D : Chain n, D.Simple → Hamilton D.Valid Flip D.left D.right)
    (N : Nat) (pairs : List (Fin n × Nat)) (len : pairs.length ≤ N)
    (cover : ∀ i b, b ∈ C.labels i → (i,b) ∈ pairs) :
    Hamilton C.Valid Flip C.left C.right := by
  induction N generalizing C pairs with
  | zero =>
    apply simple C
    intro i b h
    have := List.length_pos_of_mem (cover i b h.1)
    omega
  | succ N ih =>
    by_cases hex : ∃ i b, C.Redundant i b
    · obtain ⟨i,b,hb,hl,hr,a,ha,hne,he⟩ := hex
      have mem := cover i b hb
      apply C.restore (i := i) (a := a) (b := b) (hl := hl) (hr := hr) ha hb hne he
      have cut : (pairs.erase (i,b)).length ≤ N := by
        rw [List.length_erase_of_mem mem]
        omega
      apply ih (C.erase i b hl hr) (pairs.erase (i,b)) cut
      intro j x hx
      obtain ⟨hm,hx'⟩ := (C.mem_erase j x).mp hx
      have d : (j,x) ≠ (i,b) := by
        intro eq
        cases eq
        exact hx' rfl rfl
      exact (List.mem_erase_of_ne d).mpr (cover j x hm)
    · exact simple C (fun i b red => hex ⟨i,b,red⟩)

/-- It suffices to prove the endpoint theorem on simple lines. -/
theorem simple_reduction
    (simple : ∀ D : Chain n, D.Simple → Hamilton D.Valid Flip D.left D.right) : H n := by
  intro C
  let pairs := (List.finRange n).flatMap fun i => (C.labels i).map fun b => (i,b)
  apply C.simple_reduction_aux simple pairs.length pairs (Nat.le_refl _)
  intro i b hb
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

end Chain
end Pivot
