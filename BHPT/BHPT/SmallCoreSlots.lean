module
public import BHPT.SmallCoreConflict
public import BHPT.SmallCoreLedger

@[expose] public section

/-! An actual induced matching for the unrestricted low-degree slot
stock in Aggregate-core §1. The returned slots are edges of the
original guest, and their endpoints obey the original degree cap. -/

namespace BHPT.SmallCore

private theorem absent_color {k : Nat} (L : List (Fin k)) (lt : L.length < k) :
    ∃ x : Fin k, x ∉ L := by
  apply Classical.byContradiction
  intro none
  have sub : List.finRange k ⊆ L := by
    intro x _
    exact Classical.byContradiction fun h => none ⟨x,h⟩
  have len := (List.nodup_finRange k).length_le_of_subset sub
  simp only [List.length_finRange] at len
  omega

private theorem deepest (f : α → Nat) (L : List α) (h : L ≠ []) :
    ∃ a ∈ L, ∀ b ∈ L, f b ≤ f a := by
  induction L with
  | nil => exact False.elim (h rfl)
  | cons a L ih =>
    by_cases empty : L = []
    · subst L
      refine ⟨a,by simp,?_⟩
      intro b hb
      have eq : b = a := by simpa using hb
      simp [eq]
    obtain ⟨a',ha',maximal⟩ := ih empty
    by_cases order : f a ≤ f a'
    · exact ⟨a',List.mem_cons_of_mem _ ha',by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact order
        · exact maximal b hb⟩
    · exact ⟨a,List.mem_cons_self ..,by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact Nat.le_trans (maximal b hb) (by omega)⟩

def strongOn (T : Tree) (L : List (Edge T.order)) {k : Nat}
    (color : Edge T.order → Fin k) : Prop :=
  ∀ e ∈ L, ∀ f ∈ L, e ≠ f → closeEdges T.graph e f → color e ≠ color f

private theorem color_aux (T : Tree) (D : Nat) (r : Fin T.order)
    (fuel : Nat) (L : List (Edge T.order)) (budget : L.length ≤ fuel)
    (nd : L.Nodup) (sub : L ⊆ (retained T.graph D).edges) :
    ∃ color : Edge T.order → Fin (2*D+1), strongOn T L color := by
  classical
  induction fuel generalizing L with
  | zero =>
    have empty : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact ⟨fun _ => ⟨0,by omega⟩,by simp [strongOn]⟩
  | succ fuel ih =>
    by_cases empty : L = []
    · subst L
      exact ⟨fun _ => ⟨0,by omega⟩,by simp [strongOn]⟩
    let depths : Edge T.order → Nat := fun e => T.graph.depth r (T.graph.directedPair r e).1
    obtain ⟨e,he,largest⟩ := deepest depths L empty
    let earlier := L.erase e
    have earlier_sub : earlier ⊆ L := List.erase_subset
    have earlier_len : earlier.length ≤ fuel := by
      rw [List.length_erase_of_mem he]
      omega
    obtain ⟨old,old_ok⟩ := ih earlier earlier_len (nd.erase _)
      (fun _ h => sub (earlier_sub h))
    let B := earlier.filter fun f => decide (closeEdges T.graph e f)
    have be : e ∉ B := fun h => nd.not_mem_erase (List.mem_filter.mp h).1
    have born : e ∈ T.graph.edges := (T.graph.mem_induce _ _).mp (sub he) |>.1
    have count := earlier_conflict_count T D r (L := B) born ((nd.erase _).filter _)
      (fun _ h => sub (earlier_sub (List.mem_filter.mp h).1)) be
      (fun f h => largest f (earlier_sub (List.mem_filter.mp h).1))
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    obtain ⟨fresh,hfresh⟩ := absent_color (B.map old) (by
      rw [List.length_map]
      omega)
    let next : Edge T.order → Fin (2*D+1) := fun f => if f=e then fresh else old f
    have erase {f : Edge T.order} (hf : f ∈ L) (hne : f ≠ e) : f ∈ earlier :=
      (List.mem_erase_of_ne hne).mpr hf
    have fresh_eq {f : Edge T.order} (hf : f ∈ earlier) (h : closeEdges T.graph e f) :
        fresh ≠ old f := by
      intro eq
      exact hfresh (List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true h⟩,eq.symm⟩)
    refine ⟨next,?_⟩
    intro a ha b hb ab close
    by_cases ae : a = e
    · subst a
      simpa [next,ab.symm] using fresh_eq (erase hb ab.symm) close
    by_cases be' : b = e
    · subst b
      simpa [next,ae] using (fresh_eq (erase ha ae) (closeEdges_symm close)).symm
    simpa [next,ae,be'] using old_ok a (erase ha ae) b (erase hb be') ab close

/-- Consecutive nonempty components do not need distinct palettes; the
same original rooted order colors all retained edges simultaneously. -/
theorem retained_strong_coloring (T : Tree) (D : Nat) :
    ∃ color : Edge T.order → Fin (2*D+1),
      strongOn T (retained T.graph D).edges color := by
  let E := (retained T.graph D).edges
  exact color_aux T D ⟨0,T.nonempty⟩ E.length E (Nat.le_refl _)
    (retained T.graph D).nodup (fun _ h => h)

private def fiberCount (L : List α) (f : α → Fin k) (i : Fin k) : Nat :=
  (L.filter (fun x => decide (f x = i))).length

private theorem sum_fibers (L : List α) (f : α → Fin k) :
    Series (fiberCount L f) = L.length := by
  induction L with
  | nil =>
    change Series (fun _ : Fin k => 0) = 0
    rw [series_const,Nat.mul_zero]
  | cons x L ih =>
    have step : fiberCount (x::L) f = fun i =>
        (if f x = i then 1 else 0) + fiberCount L f i := by
      funext i
      by_cases eq : f x = i <;> simp [fiberCount,eq,Nat.add_comm]
    rw [step,series_add,series_point,ih]
    simp [Nat.add_comm]

structure InducedSlots (T : Tree) (D : Nat) (chosen : List (Edge T.order)) : Prop where
  distinct : chosen.Nodup
  originalLow : chosen ⊆ (retained T.graph D).edges
  separated : ∀ e ∈ chosen, ∀ f ∈ chosen, e ≠ f → ¬closeEdges T.graph e f

theorem slot_edges_orig (T : Tree) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {e : Edge T.order} (he : e ∈ L) :
    e ∈ T.graph.edges ∧ T.graph.degree e.low ≤ D ∧ T.graph.degree e.high ≤ D := by
  have got := (T.graph.mem_induce _ e).mp (slots.originalLow he)
  exact ⟨got.1,(mem_lowLabels _ _ _).mp got.2.1,(mem_lowLabels _ _ _).mp got.2.2⟩

theorem induced_slot_supply (T : Tree) (D : Nat) :
    ∃ L : List (Edge T.order), InducedSlots T D L ∧
      T.coreCount ≤ 2*(highLabels T.graph D).length + 2*((2*D+1)*L.length) := by
  obtain ⟨color,h⟩ := retained_strong_coloring T D
  let E := (retained T.graph D).edges
  let deficit : Fin (2*D+1) → Nat := fun i => E.length - fiberCount E color i
  let j := leastBin deficit
  let L := E.filter (fun e => decide (color e = j))
  have atMost (i : Fin (2*D+1)) : fiberCount E color i ≤ E.length :=
    List.filter_sublist.length_le
  have compare (i : Fin (2*D+1)) : fiberCount E color i ≤ L.length := by
    have le : E.length - L.length ≤ E.length - fiberCount E color i :=
      leastBin_spec deficit i
    have a := atMost i
    have b : L.length ≤ E.length := atMost j
    omega
  have mass := series_le (fiberCount E color) (fun _ => L.length) compare
  rw [sum_fibers,series_const] at mass
  refine ⟨L, ⟨(retained T.graph D).nodup.filter _,fun _ h => (List.mem_filter.mp h).1,?_⟩,?_⟩
  · intro e he f hf ne close
    have ue := List.mem_filter.mp he
    have uf := List.mem_filter.mp hf
    exact (h e ue.1 f uf.1 ne close)
      ((of_decide_eq_true ue.2).trans (of_decide_eq_true uf.2).symm)
  · have bound := retained_supply T D
    change T.coreCount ≤ 2 * (highLabels T.graph D).length + 2 * E.length at bound
    omega

/-- The paper's ordinary-slot bound at reciprocal scale `γ=1/q`.
The original nonleaf threshold is strict. No bounded-degree hypothesis
is imposed on the original unrestricted guest. -/
theorem ordinary_slot_supply (T : Tree) (n q : Nat) (qpos : 1 ≤ q)
    (fits : T.size ≤ n) (stock : n < (4*q)*T.coreCount) :
    ∃ L : List (Edge T.order), InducedSlots T (64*q) L ∧
      n < (10000*(q*q))*L.length := by
  let H := (highLabels T.graph (64*q)).length
  obtain ⟨L,hL,space⟩ := induced_slot_supply T (64*q)
  refine ⟨L,hL,?_⟩
  have hd : (64*q+1)*H ≤ 2*n :=
    Nat.le_trans (high_count T.graph (64*q)) (Nat.mul_le_mul_left 2 fits)
  have hd' : (64*q)*H ≤ 2*n :=
    Nat.le_trans (Nat.mul_le_mul_right H (Nat.le_succ _)) hd
  have hd'' : (64*q)*H = 2*((32*q)*H) := by simp only [← Nat.mul_assoc]
  rw [hd''] at hd'
  have hh : (32*q)*H ≤ n := by omega
  have colors : 2*(64*q)+1 ≤ 129*q := by
    rw [← Nat.mul_assoc]
    change 128*q+1 ≤ 129*q
    omega
  have bound : T.coreCount ≤ 2*H + 2*((129*q)*L.length) :=
    Nat.le_trans space (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L.length colors)) (2*H))
  have expanded := Nat.mul_le_mul_left (16*q) bound
  rw [Nat.mul_add] at expanded
  have lef : (16*q)*T.coreCount = 4*((4*q)*T.coreCount) := by
    simp only [← Nat.mul_assoc]
  have r₁ : (16*q)*(2*H) = (32*q)*H := by
    calc
      _ = (16*2)*q*H := by ac_rfl
      _ = _ := rfl
  have r₂ : (16*q)*(2*((129*q)*L.length)) = (4128*(q*q))*L.length := by
    calc
      _ = (16*2*129)*(q*q)*L.length := by ac_rfl
      _ = _ := rfl
  rw [lef,r₁,r₂] at expanded
  have main : n < (4128*(q*q))*L.length := by omega
  exact Nat.lt_of_lt_of_le main (by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_right _ (by decide))

end BHPT.SmallCore
