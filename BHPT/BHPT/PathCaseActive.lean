module
public import BHPT.PathCaseParity
public import BHPT.PathChestModel

@[expose] public section

/-! Exact geometric Stage C/F boundary. The unused graph belongs to
the full host; quasisets look only at its two active halves. -/

namespace BHPT.PathCase

structure SideLayout (n : Nat) where
  left : Edge.Embedding n (hostOrder n)
  right : Edge.Embedding n (hostOrder n)
  special : Fin (hostOrder n)
  separate : ∀ x y, left.toFun x ≠ right.toFun y
  left_active : ∀ x, left.toFun x ≠ special
  right_active : ∀ x, right.toFun x ≠ special
  exhaustive : ∀ x, x = special ∨ (∃ a, left.toFun a = x) ∨ (∃ a, right.toFun a = x)

namespace SideLayout

def standard (n : Nat) : SideLayout n where
  left := ⟨fun a => ⟨a.val, by unfold hostOrder; have ha := a.isLt; omega⟩,
    fun h => Fin.ext (congrArg (fun z : Fin (hostOrder n) => z.val) h)⟩
  right := ⟨fun a => ⟨n+a.val, by unfold hostOrder; have ha := a.isLt; omega⟩,
    fun h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  special := ⟨2*n, by unfold hostOrder; omega⟩
  separate := by
    intro a b eq
    have ha := a.isLt
    have e := congrArg Fin.val eq
    change a.val = n+b.val at e
    omega
  left_active := by
    intro a eq
    have ha := a.isLt
    have e := congrArg Fin.val eq
    change a.val = 2*n at e
    omega
  right_active := by
    intro a eq
    have ha := a.isLt
    have e := congrArg Fin.val eq
    change n+a.val = 2*n at e
    omega
  exhaustive := by
    intro x
    have hx := x.isLt
    change x.val < 2*n+1 at hx
    by_cases o : x.val = 2*n
    · exact .inl (Fin.ext o)
    by_cases l : x.val < n
    · exact .inr (.inl ⟨⟨x.val,l⟩, Fin.ext rfl⟩)
    · refine .inr (.inr ⟨⟨x.val-n, by omega⟩, Fin.ext ?_⟩)
      change n+(x.val-n)=x.val
      omega

def arc (L : SideLayout n) (e : Fin n × Fin n) : Edge (hostOrder n) :=
  Edge.ofDistinct (L.left.toFun e.1) (L.right.toFun e.2) (L.separate _ _)

def activePart (L : SideLayout n) (xs : List (Fin (hostOrder n))) :
    List (Fin (hostOrder n)) := xs.filter fun x => decide (x ≠ L.special)

theorem mem_activePart_iff (L : SideLayout n) (xs : List (Fin (hostOrder n)))
    (x : Fin (hostOrder n)) :
    x ∈ L.activePart xs ↔ x ∈ xs ∧ x ≠ L.special := by
  simp [activePart]

theorem left_membership (L : SideLayout n) (xs : List (Fin (hostOrder n))) (a : Fin n) :
    L.left.toFun a ∈ L.activePart xs ↔ L.left.toFun a ∈ xs := by
  rw [L.mem_activePart_iff]
  exact ⟨And.left, fun h => ⟨h, L.left_active a⟩⟩

theorem right_membership (L : SideLayout n) (xs : List (Fin (hostOrder n))) (a : Fin n) :
    L.right.toFun a ∈ L.activePart xs ↔ L.right.toFun a ∈ xs := by
  rw [L.mem_activePart_iff]
  exact ⟨And.left, fun h => ⟨h, L.right_active a⟩⟩

theorem special_not_mem (L : SideLayout n) (xs : List (Fin (hostOrder n))) :
    L.special ∉ L.activePart xs := by
  exact fun h => ((L.mem_activePart_iff xs _).mp h).2 rfl

private theorem ends_are_active {f : Edge.Embedding n (hostOrder n)} {o : Fin (hostOrder n)}
    (h : ∀ x, f.toFun x ≠ o) (e : Edge n) :
    (Edge.map f e).low ≠ o ∧ (Edge.map f e).high ≠ o := by
  unfold Edge.map Edge.ofDistinct
  split <;> exact ⟨h _, h _⟩

theorem left_ends_active (L : SideLayout n) (e : Edge n) :
    (Edge.map L.left e).low ≠ L.special ∧ (Edge.map L.left e).high ≠ L.special :=
  ends_are_active L.left_active e

theorem right_ends_active (L : SideLayout n) (e : Edge n) :
    (Edge.map L.right e).low ≠ L.special ∧ (Edge.map L.right e).high ≠ L.special :=
  ends_are_active L.right_active e

theorem cross_ends_active (L : SideLayout n) (e : Fin n × Fin n) :
    (L.arc e).low ≠ L.special ∧ (L.arc e).high ≠ L.special := by
  unfold arc Edge.ofDistinct
  split
  · exact ⟨L.left_active _, L.right_active _⟩
  · exact ⟨L.right_active _, L.left_active _⟩

end SideLayout

private theorem series_zero_values (n : Nat) : (Series fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => exact series_zero _
  | succ n ih => rw [series_succ, ih]

private theorem sum_flag (p : α → Bool) (xs : List α) :
    (xs.map fun x => if p x then 1 else 0).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : p a <;> simp [h, ih, Nat.add_comm]

/-- Sum the in-counts of a literal finite table. There is no
distinctness requirement for its rows. -/
theorem series_count_fibres (f : α → Fin n) (xs : List α) :
    (Series fun z => xs.countP (fun a => f a == z)) = xs.length := by
  induction xs with
  | nil => exact series_zero_values n
  | cons a xs ih =>
    have pointSum : (Series fun z : Fin n => if f a == z then 1 else 0) = 1 := by
      have e : ((List.finRange n).filter fun z => f a == z).Perm [f a] :=
        (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
          (fun z => by
            simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, List.mem_singleton]
            exact eq_comm)
      have count := e.length_eq
      rw [← List.countP_eq_length_filter] at count
      have eql : ((List.finRange n).map (fun z => if f a == z then 1 else 0)).sum =
          (Series fun z : Fin n => if f a == z then 1 else 0) := by
        simp [List.finRange, List.map_ofFn, Function.comp_def, Series]
      rw [← eql, sum_flag, count]
      rfl
    calc
      (Series fun z => (a :: xs).countP (fun t => f t == z)) =
          (Series fun z => (if f a == z then 1 else 0) + xs.countP (fun t => f t == z)) := by
        congr
        funext z
        by_cases b : f a == z <;> simp [b, Nat.add_comm]
      _ = 1 + xs.length := by rw [series_add, pointSum, ih]
      _ = (a :: xs).length := by simp [Nat.add_comm]

theorem series_degree {v : Nat} (G : Graph v) :
    (Series fun z => G.degree z) = 2 * G.edges.length := by
  have h := G.degree_sum (List.finRange v) (List.nodup_finRange _) (fun e _ =>
    ⟨List.mem_finRange e.low, List.mem_finRange e.high⟩)
  simpa only [Series, List.finRange, List.map_ofFn, Function.comp_def] using h

/-- Exact F data before its projection into the generic six-role chest.
The three stock lists must cover the literal residual graph. The
cross-count identity is proved from the total and the degree equations. -/
structure FStock {n : Nat} (L : SideLayout n) (j : Nat) where
  residual : Graph (hostOrder n)
  cross : List (Fin n × Fin n)
  cross_unique : cross.Nodup
  cross_no_index : ∀ e ∈ cross, e.1 ≠ e.2
  minus : Graph n
  plus : Graph n
  blocks : ((minus.edges.map (Edge.map L.left) ++
     plus.edges.map (Edge.map L.right)) ++ cross.map L.arc).Perm residual.edges
  pending : List (Fin j × Fin n)
  pending_unique : pending.Nodup
  forbidden : Fin j → List (Fin (hostOrder n))
  exact_budget : residual.edges.length = 3 * pending.length
  minus_balance : ∀ x, minus.degree x = cross.countP (fun a => a.1 == x) +
    pending.countP (fun a => a.2 == x)
  plus_balance : ∀ x, plus.degree x = cross.countP (fun a => a.2 == x) +
    pending.countP (fun a => a.2 == x)

namespace FStock

variable {n j : Nat} {L : SideLayout n}

theorem block_lengths (F : FStock L j) :
    F.minus.edges.length = F.pending.length ∧
    F.plus.edges.length = F.pending.length ∧ F.cross.length = F.pending.length := by
  have m : (Series fun x => F.minus.degree x) =
      (Series fun x => F.cross.countP (fun a => a.1 == x) +
        F.pending.countP (fun a => a.2 == x)) := congrArg Series (funext F.minus_balance)
  have p : (Series fun x => F.plus.degree x) =
      (Series fun x => F.cross.countP (fun a => a.2 == x) +
        F.pending.countP (fun a => a.2 == x)) := congrArg Series (funext F.plus_balance)
  rw [series_degree, series_add, series_count_fibres, series_count_fibres] at m p
  have h := F.blocks.length_eq
  simp only [List.length_append, List.length_map, F.exact_budget] at h
  omega

def chest (F : FStock L j) : Chest n j where
  cross := F.cross
  cross_nodup := F.cross_unique
  cross_ne := F.cross_no_index
  minus := F.minus
  plus := F.plus
  freeMinus := fun s x => decide (L.left.toFun x ∉ L.activePart (F.forbidden s))
  freePlus := fun s x => decide (L.right.toFun x ∉ L.activePart (F.forbidden s))
  pending := F.pending
  pending_nodup := F.pending_unique
  total := F.block_lengths.2.2
  minus_degree := F.minus_balance
  plus_degree := F.plus_balance

theorem chest_left_free (F : FStock L j) (s : Fin j) (x : Fin n) :
    F.chest.freeMinus s x = true ↔ L.left.toFun x ∉ F.forbidden s := by
  change decide (L.left.toFun x ∉ L.activePart (F.forbidden s)) = true ↔ _
  rw [decide_eq_true_eq, L.left_membership]

theorem chest_right_free (F : FStock L j) (s : Fin j) (x : Fin n) :
    F.chest.freePlus s x = true ↔ L.right.toFun x ∉ F.forbidden s := by
  change decide (L.right.toFun x ∉ L.activePart (F.forbidden s)) = true ↔ _
  rw [decide_eq_true_eq, L.right_membership]

/-- A fresh physical edge at or after this boundary cannot acquire
the spent odd site. The original full guest mask may still contain it. -/
theorem no_odd_edge (F : FStock L j) {e : Edge (hostOrder n)}
    (h : e ∈ F.residual.edges) : e.low ≠ L.special ∧ e.high ≠ L.special := by
  have m := F.blocks.mem_iff.mpr h
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with l | r
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp l
      exact L.left_ends_active a
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp r
      exact L.right_ends_active a
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp m
    exact L.cross_ends_active a

end FStock

end BHPT.PathCase
