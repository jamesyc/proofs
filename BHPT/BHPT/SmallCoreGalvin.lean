module
public import BHPT.SmallCoreRankedLists
public import BHPT.SmallCoreLayers
public import BHPT.PinColor

@[expose] public section

/-! Finite bipartite list-edge coloring (Galvin), with stable matching
on literal copy IDs and a checked ordinary ranking from the same
ordered multigraph. No stable matching or list-coloring result is
postulated. -/
namespace BHPT.SmallCore
namespace BipartiteCopies

open AtomPrep
variable {l r p k : Nat} (G : BipartiteCopies l r p)

def orderedLines : List (PinColor.Line l r) :=
  List.ofFn fun e : Fin p => (G.left e,G.right e)

theorem orderedLines_left (x : Fin l) :
    PinColor.degree G.orderedLines (Sum.inl x)=G.leftDegree x := by
  have unfoldList : G.orderedLines=(List.finRange p).map (fun e => (G.left e,G.right e)) := by
    simp [orderedLines,List.finRange,List.map_ofFn,Function.comp_def]
  rw [unfoldList]
  simp [PinColor.degree,leftDegree,bucket,List.filter_map,Function.comp_def,
    PinColor.touch,PinColor.left,PinColor.right,eq_comm]

theorem orderedLines_right (y : Fin r) :
    PinColor.degree G.orderedLines (Sum.inr y)=G.rightDegree y := by
  have unfoldList : G.orderedLines=(List.finRange p).map (fun e => (G.left e,G.right e)) := by
    simp [orderedLines,List.finRange,List.map_ofFn,Function.comp_def]
  rw [unfoldList]
  simp [PinColor.degree,rightDegree,bucket,List.filter_map,Function.comp_def,
    PinColor.touch,PinColor.left,PinColor.right,eq_comm]

/-- Ordinary Δ-ranking with explicit identities carried by original
positions, so even equal endpoint pairs remain distinct copies. -/
theorem proper_rank (left : ∀ a,G.leftDegree a≤k) (right : ∀ b,G.rightDegree b≤k) :
    ∃ rank : Fin p→Fin k,
      (∀ e f,G.left e=G.left f → rank e=rank f → e=f) ∧
      (∀ e f,G.right e=G.right f → rank e=rank f → e=f) := by
  have cut (v : PinColor.Port l r) : PinColor.degree G.orderedLines v≤k := by
    cases v with
    | inl x => simpa only [orderedLines_left] using left x
    | inr y => simpa only [orderedLines_right] using right y
  obtain ⟨C,lineEq,good⟩ := PinColor.bipartite_coloring G.orderedLines cut
  have Csize : C.length=p := by
    have eq := congrArg List.length lineEq
    simpa [orderedLines] using eq
  let item (e : Fin p) : PinColor.Ink l r k := C[e.val]'(by rw [Csize]; exact e.isLt)
  let rank (e : Fin p) := (item e).2
  have roles (e : Fin p) : (item e).1=(G.left e,G.right e) := by
    have fact := congrArg (fun L : List (PinColor.Line l r) => L[e.val]?) lineEq
    have c : e.val<C.length := by rw [Csize]; exact e.isLt
    have d : e.val<G.orderedLines.length := by simp [orderedLines]
    rw [List.getElem?_map,List.getElem?_eq_getElem c,List.getElem?_eq_getElem d] at fact
    have rightEq : G.orderedLines[e.val]'d=(G.left e,G.right e) := by
      simp [orderedLines,List.getElem_ofFn]
    rw [rightEq] at fact
    exact Option.some.inj fact
  have directed (a b : Fin p) (increasing : a.val<b.val) (v : PinColor.Port l r)
      (touchA : PinColor.touch v (item a).1) (touchB : PinColor.touch v (item b).1) :
      rank a≠rank b := by
    have ha : a.val<C.length := by rw [Csize]; exact a.isLt
    have hb : b.val<C.length := by rw [Csize]; exact b.isLt
    exact List.Pairwise.rel_getElem_of_lt ha hb good increasing v touchA touchB
  have proper (a b : Fin p) (v : PinColor.Port l r)
      (touchA : PinColor.touch v (item a).1) (touchB : PinColor.touch v (item b).1)
      (same : rank a=rank b) : a=b := by
    by_cases eq : a.val=b.val
    · exact Fin.ext eq
    · by_cases lt : a.val<b.val
      · exact False.elim (directed a b lt v touchA touchB same)
      · exact False.elim (directed b a (by omega) v touchB touchA same.symm)
  refine ⟨rank,?_,?_⟩
  · intro a b same colour
    apply proper a b (Sum.inl (G.left a)) _ _ colour
    · rw [roles]
      exact .inl rfl
    · rw [roles]
      exact .inl (congrArg Sum.inl same)
  · intro a b same colour
    apply proper a b (Sum.inr (G.right a)) _ _ colour
    · rw [roles]
      exact .inr rfl
    · rw [roles]
      exact .inr (congrArg Sum.inr same)

/-- Every physical edge copy gets a permitted color. Copies sharing
either endpoint have different colors, even when they share both. -/
theorem galvin {β : Type} [DecidableEq β] (degreeLeft : ∀ a,G.leftDegree a≤k)
    (degreeRight : ∀ b,G.rightDegree b≤k) (allowed : Fin p→List β)
    (distinct : ∀ e,(allowed e).Nodup) (enough : ∀ e,k≤(allowed e).length) :
    ∃ colour : Fin p→β,
      (∀ e,colour e∈allowed e) ∧
      (∀ e f,G.left e=G.left f → colour e=colour f → e=f) ∧
      (∀ e f,G.right e=G.right f → colour e=colour f → e=f) := by
  obtain ⟨rank,L,R⟩ := G.proper_rank degreeLeft degreeRight
  obtain ⟨paint⟩ := StableCopies.ranked_list_color (List.finRange p) (List.nodup_finRange _)
    G.left G.right rank (fun e _ f _ => L e f) (fun e _ f _ => R e f) allowed
    (fun e _ => distinct e) (fun e _ => enough e)
  let colour (e : Fin p) := paint.shade ⟨e,List.mem_finRange e⟩
  exact ⟨colour,fun e => paint.permitted ⟨e,List.mem_finRange e⟩,
    fun _ _ a b => congrArg Subtype.val (paint.left_proper a b),
    fun _ _ a b => congrArg Subtype.val (paint.right_proper a b)⟩

end BipartiteCopies
end BHPT.SmallCore
