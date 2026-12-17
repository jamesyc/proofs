module
public import BHPT.Stock

@[expose] public section

namespace BHPT

namespace Graph

def AdjacentAlong (G : Graph v) (L : List (Fin v)) : Prop :=
  ∀ (i : Nat) (hi : i+1 < L.length), G.Adj (L[i]'(by omega)) (L[i+1]'hi)

end Graph

namespace BarePacking

variable {T : Tree}

def blockLabel (L : List (Fin T.order)) (b : Fin (L.length / 18)) (i : Fin 18) : Fin T.order :=
  L[18*b.val+i.val]'(by
    have hb := b.isLt
    have hi := i.isLt
    have hd := Nat.mod_add_div L.length 18
    omega)

def fromChain (L : List (Fin T.order)) (unique : L.Nodup)
    (adj : T.graph.AdjacentAlong L) (bare : ∀ x ∈ L, T.graph.degree x = 2) :
    BarePacking T where
  count := L.length / 18
  paths b := {
    label := blockLabel L b
    distinct := by
      intro a c eq
      have h := (unique.getElem_inj).mp eq
      exact Fin.ext (by omega)
    adjacent := by
      intro i
      have hi := i.isLt
      have hb := b.isLt
      have hd := Nat.mod_add_div L.length 18
      have h : 18*b.val+i.val+1 < L.length := by omega
      exact adj _ h
    degreeTwo := by
      intro i
      apply bare
      exact List.getElem_mem _
  }
  vertexDisjoint := by
    intro b c ne i j eq
    have h := (unique.getElem_inj).mp eq
    have hi := i.isLt
    have hj := j.isLt
    exact ne (Fin.ext (by omega))

theorem fromChain_mem (L : List (Fin T.order)) (unique : L.Nodup)
    (adj : T.graph.AdjacentAlong L) (bare : ∀ x ∈ L, T.graph.degree x = 2)
    (b : Fin (fromChain L unique adj bare).count) (i : Fin 18) :
    ((fromChain L unique adj bare).paths b).label i ∈ L :=
  List.getElem_mem _

def empty (T : Tree) : BarePacking T where
  count := 0
  paths b := b.elim0
  vertexDisjoint := by
    intro a
    exact a.elim0

/-- Two witnesses can be combined without losing an endpoint or changing
the choice of labels in either path family. -/
def append (P Q : BarePacking T)
    (different : ∀ a b (i j : Fin 18), (P.paths a).label i ≠ (Q.paths b).label j) :
    BarePacking T where
  count := P.count + Q.count
  paths := Fin.addCases P.paths Q.paths
  vertexDisjoint := by
    intro a b ne i j
    induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b =>
        have h : a ≠ b := fun eq => ne (congrArg (Fin.castAdd Q.count) eq)
        simpa only [Fin.addCases_left] using P.vertexDisjoint h i j
      | right b =>
        simpa only [Fin.addCases_left, Fin.addCases_right] using different a b i j
    | right a =>
      induction b using Fin.addCases with
      | left b =>
        simpa only [Fin.addCases_left, Fin.addCases_right] using (Ne.symm (different b a j i))
      | right b =>
        have h : a ≠ b := fun eq => ne (congrArg (Fin.natAdd P.count) eq)
        simpa only [Fin.addCases_right] using Q.vertexDisjoint h i j

theorem append_mem (P Q : BarePacking T) (L : List (Fin T.order))
    (different : ∀ a b (i j : Fin 18), (P.paths a).label i ≠ (Q.paths b).label j)
    (memP : ∀ b i, (P.paths b).label i ∈ L) (memQ : ∀ b i, (Q.paths b).label i ∈ L) :
    ∀ b i, ((P.append Q different).paths b).label i ∈ L := by
  intro b
  refine Fin.addCases ?_ ?_ b
  · intro a i
    simpa only [append, Fin.addCases_left] using memP a i
  · intro a i
    simpa only [append, Fin.addCases_right] using memQ a i

theorem fromChains {T : Tree} (L : List (List (Fin T.order)))
    (unique : L.flatten.Nodup) (adj : ∀ l ∈ L, T.graph.AdjacentAlong l)
    (bare : ∀ x ∈ L.flatten, T.graph.degree x = 2) :
    ∃ P : BarePacking T, P.count = bareBlocks (L.map List.length) ∧
      ∀ b i, (P.paths b).label i ∈ L.flatten := by
  induction L with
  | nil =>
    refine ⟨empty T, rfl, ?_⟩
    intro b
    exact b.elim0
  | cons l L ih =>
    simp only [List.flatten_cons, List.nodup_append] at unique
    have la := adj l (List.mem_cons_self ..)
    have lb : ∀ x ∈ l, T.graph.degree x = 2 :=
      fun x hx => bare x (List.mem_append_left _ hx)
    let P := fromChain l unique.1 la lb
    obtain ⟨Q,hQ,hMemQ⟩ := ih unique.2.1
      (fun m hm => adj m (List.mem_cons_of_mem l hm))
      (fun x hx => bare x (List.mem_append_right _ hx))
    have hdisj (a b) (i j : Fin 18) : (P.paths a).label i ≠ (Q.paths b).label j :=
      unique.2.2 _ (fromChain_mem l unique.1 la lb a i) _ (hMemQ b j)
    refine ⟨P.append Q hdisj, ?_, ?_⟩
    · change l.length/18+Q.count = _
      simp [hQ, bareBlocks]
    · exact append_mem P Q _ hdisj
        (fun a i => List.mem_append_left _ (fromChain_mem l unique.1 la lb a i))
        (fun b j => List.mem_append_right _ (hMemQ b j))

end BarePacking

/-- The exact output needed from the removal of the core leaf parents
and core branching vertices. This is not a premise of BHPT itself. -/
structure CoreChainCover (T : Tree) where
  removedCount : Nat
  chains : List (List (Fin T.order))
  coversCore : T.coreCount ≤ removedCount + chains.flatten.length
  removedBound : removedCount ≤ 2*T.leafParents
  chainsBound : chains.length ≤ 2*T.leafParents
  noRepeat : chains.flatten.Nodup
  adjacent : ∀ l ∈ chains, T.graph.AdjacentAlong l
  degreeTwo : ∀ x ∈ chains.flatten, T.graph.degree x = 2

theorem CoreChainCover.toStock (C : CoreChainCover T) :
    ∃ P : BarePacking T, T.coreExcess ≤ 36*T.leafParents+18*P.count := by
  obtain ⟨P,hP,_⟩ := BarePacking.fromChains C.chains C.noRepeat C.adjacent C.degreeTwo
  refine ⟨P, core_excess_of_chain_partition (removed := C.removedCount) (C.chains.map List.length) ?_ ?_ ?_ ?_⟩
  · simpa only [List.length_flatten] using C.coversCore
  · exact C.removedBound
  · simpa only [List.length_map] using C.chainsBound
  · exact Nat.le_of_eq hP.symm

end BHPT
