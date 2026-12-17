module
public import BHPT.SmallCoreFamilySplit

@[expose] public section

namespace BHPT.SmallCore

variable {F : Family a} {G : Family b} {F' : Family c} {G' : Family d}

def Refinement.appendTarget (A : Refinement F F') (B : Refinement G G') :
    Fin (a+b) → Fin (c+d) :=
  Fin.addCases (fun i => (A.target i).castAdd d) (fun j => (B.target j).natAdd c)

def Refinement.appendEmbed (A : Refinement F F') (B : Refinement G G')
    (i : Fin (a+b)) : Edge.Embedding ((Family.append F G) i).order
      ((Family.append F' G') (A.appendTarget B i)).order := by
  induction i using Fin.addCases with
  | left i => simpa [Family.append, Refinement.appendTarget] using A.embed i
  | right j => simpa [Family.append, Refinement.appendTarget, Fin.addCases_right] using B.embed j

theorem append_target_left (A : Refinement F F') (B : Refinement G G') (i : Fin a) :
    A.appendTarget B (i.castAdd b) = (A.target i).castAdd d :=
  Fin.addCases_left i

theorem append_target_right (A : Refinement F F') (B : Refinement G G') (j : Fin b) :
    A.appendTarget B (j.natAdd a) = (B.target j).natAdd c :=
  Fin.addCases_right j

theorem append_left_cell (i : Fin a) : Family.append F G (i.castAdd b) = F i :=
  Fin.addCases_left i

theorem append_right_cell (j : Fin b) : Family.append F G (j.natAdd a) = G j :=
  Fin.addCases_right j

private theorem lift_map {T U T' U' : Tree} (h : T=T') (k : U=U')
    (f : Edge.Embedding T.order U.order) (g : Edge.Embedding T'.order U'.order)
    (e : Edge T.order) (e' : Edge T'.order) (hf : HEq f g) (he : HEq e e') :
    HEq (Edge.map f e) (Edge.map g e') := by
  cases h
  cases k
  exact heq_of_eq (by rw [eq_of_heq hf, eq_of_heq he])

private theorem edge_mem_heq {T U : Tree} (h : T=U) {e : Edge T.order} {f : Edge U.order}
    (he : HEq e f) : e ∈ T.graph.edges ↔ f ∈ U.graph.edges := by
  cases h
  cases eq_of_heq he
  rfl

private theorem embed_left (A : Refinement F F') (B : Refinement G G') (i : Fin a) :
    HEq (A.appendEmbed B (i.castAdd b)) (A.embed i) := by
  unfold Refinement.appendEmbed
  simp only [Fin.addCases_left]
  exact cast_heq _ _

private theorem embed_right (A : Refinement F F') (B : Refinement G G') (j : Fin b) :
    HEq (A.appendEmbed B (j.natAdd a)) (B.embed j) := by
  unfold Refinement.appendEmbed
  simp only [Fin.addCases_right]
  exact cast_heq _ _

private def leftEdge (i : Fin a) (e : Edge ((Family.append F G) (i.castAdd b)).order) :
    Edge (F i).order :=
  cast (congrArg (fun T : Tree => Edge T.order) (append_left_cell i)) e

private def rightEdge (j : Fin b) (e : Edge ((Family.append F G) (j.natAdd a)).order) :
    Edge (G j).order :=
  cast (congrArg (fun T : Tree => Edge T.order) (append_right_cell j)) e

private theorem leftEdge_heq (i : Fin a)
    (e : Edge ((Family.append F G) (i.castAdd b)).order) :
    HEq e (leftEdge i e) := (cast_heq _ _).symm

private theorem rightEdge_heq (j : Fin b)
    (e : Edge ((Family.append F G) (j.natAdd a)).order) :
    HEq e (rightEdge j e) := (cast_heq _ _).symm

private theorem append_left_map (A : Refinement F F') (B : Refinement G G') (i : Fin a)
    (e : Edge ((Family.append F G) (i.castAdd b)).order) :
    HEq (Edge.map (A.appendEmbed B (i.castAdd b)) e) (Edge.map (A.embed i) (leftEdge i e)) :=
  lift_map (append_left_cell i) (by rw [append_target_left, append_left_cell])
    _ _ _ _ (embed_left A B i) (leftEdge_heq i e)

private theorem append_right_map (A : Refinement F F') (B : Refinement G G') (j : Fin b)
    (e : Edge ((Family.append F G) (j.natAdd a)).order) :
    HEq (Edge.map (A.appendEmbed B (j.natAdd a)) e) (Edge.map (B.embed j) (rightEdge j e)) :=
  lift_map (append_right_cell j) (by rw [append_target_right, append_right_cell])
    _ _ _ _ (embed_right A B j) (rightEdge_heq j e)

private theorem append_inside (A : Refinement F F') (B : Refinement G G') (i : Fin (a+b))
    (e : Edge ((Family.append F G) i).order) (he : e ∈ ((Family.append F G) i).graph.edges) :
    Edge.map (A.appendEmbed B i) e ∈ ((Family.append F' G') (A.appendTarget B i)).graph.edges := by
  induction i using Fin.addCases with
  | left i =>
    apply (edge_mem_heq (by rw [append_target_left, append_left_cell]) (append_left_map A B i e)).mpr
    exact A.edgeInside i _ ((edge_mem_heq (append_left_cell i) (leftEdge_heq i e)).mp he)
  | right j =>
    apply (edge_mem_heq (by rw [append_target_right, append_right_cell]) (append_right_map A B j e)).mpr
    exact B.edgeInside j _ ((edge_mem_heq (append_right_cell j) (rightEdge_heq j e)).mp he)


private theorem append_separate (A : Refinement F F') (B : Refinement G G')
    (i j : Fin (a+b)) (e : Edge ((Family.append F G) i).order)
    (f : Edge ((Family.append F G) j).order)
    (he : e ∈ ((Family.append F G) i).graph.edges)
    (hf : f ∈ ((Family.append F G) j).graph.edges)
    (eq : (⟨A.appendTarget B i, Edge.map (A.appendEmbed B i) e⟩ :
      Leaf.Occurrence (Family.append F' G')) =
      ⟨A.appendTarget B j, Edge.map (A.appendEmbed B j) f⟩) :
    (⟨i,e⟩ : Leaf.Occurrence (Family.append F G)) = ⟨j,f⟩ := by
  have targetEq : A.appendTarget B i = A.appendTarget B j := congrArg Sigma.fst eq
  have edgeEq := (Sigma.mk.inj eq).2
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [append_target_left,append_target_left] at targetEq
      have vals := congrArg (fun k : Fin (c+d) => k.val) targetEq
      have idx : A.target i = A.target j := Fin.ext vals
      have q : (⟨i,leftEdge i e⟩ : Leaf.Occurrence F) = ⟨j,leftEdge j f⟩ :=
        A.separate
          (Leaf.occurs_iff.mpr ((edge_mem_heq (append_left_cell i) (leftEdge_heq i e)).mp he))
          (Leaf.occurs_iff.mpr ((edge_mem_heq (append_left_cell j) (leftEdge_heq j f)).mp hf))
          (Sigma.ext idx ((append_left_map A B i e).symm.trans (edgeEq.trans (append_left_map A B j f))))
      exact Sigma.ext (congrArg (fun k : Fin a => k.castAdd b) (congrArg Sigma.fst q))
        ((leftEdge_heq i e).trans ((Sigma.mk.inj q).2.trans (leftEdge_heq j f).symm))
    | right j =>
      rw [append_target_left,append_target_right] at targetEq
      have z := congrArg Fin.val targetEq
      simp at z
      omega
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [append_target_right,append_target_left] at targetEq
      have z := congrArg Fin.val targetEq
      simp at z
      omega
    | right j =>
      rw [append_target_right,append_target_right] at targetEq
      have vals := congrArg Fin.val targetEq
      have idx : B.target i = B.target j := Fin.ext (by simp at vals; omega)
      have q : (⟨i,rightEdge i e⟩ : Leaf.Occurrence G) = ⟨j,rightEdge j f⟩ :=
        B.separate
          (Leaf.occurs_iff.mpr ((edge_mem_heq (append_right_cell i) (rightEdge_heq i e)).mp he))
          (Leaf.occurs_iff.mpr ((edge_mem_heq (append_right_cell j) (rightEdge_heq j f)).mp hf))
          (Sigma.ext idx ((append_right_map A B i e).symm.trans (edgeEq.trans (append_right_map A B j f))))
      exact Sigma.ext (congrArg (fun k : Fin b => k.natAdd a) (congrArg Sigma.fst q))
        ((rightEdge_heq i e).trans ((Sigma.mk.inj q).2.trans (rightEdge_heq j f).symm))

/-- Put two exact occurrence refinements on disjoint sides of an appended family. -/
def Refinement.append (A : Refinement F F') (B : Refinement G G') :
    Refinement (Family.append F G) (Family.append F' G') where
  target := A.appendTarget B
  embed := A.appendEmbed B
  edgeInside := append_inside A B
  separate := by
    rintro ⟨i,e⟩ ⟨j,f⟩ he hf eq
    exact append_separate A B i j e f (Leaf.occurs_iff.mp he) (Leaf.occurs_iff.mp hf) eq



/-- Reassociate families without changing an index's ordinal or any tree. -/
def Refinement.appendAssoc (F : Family a) (G : Family b) (H : Family c) :
    Refinement (Family.append F (Family.append G H)) (Family.append (Family.append F G) H) :=
  namedRefinement _ _ (Fin.cast (Nat.add_assoc a b c).symm)
    (fun h => Fin.ext (congrArg (fun k : Fin ((a+b)+c) => k.val) h)) (by
      intro i
      induction i using Fin.addCases with
      | left i =>
        rw [append_left_cell]
        rw [show Fin.cast (Nat.add_assoc a b c).symm (i.castAdd (b+c))=(i.castAdd b).castAdd c
          from Fin.ext rfl,append_left_cell,append_left_cell]
      | right j =>
        rw [append_right_cell]
        induction j using Fin.addCases with
        | left j =>
          rw [append_left_cell]
          rw [show Fin.cast (Nat.add_assoc a b c).symm ((j.castAdd c).natAdd a)=(j.natAdd a).castAdd c
            from Fin.ext rfl,append_left_cell,append_right_cell]
        | right j =>
          rw [append_right_cell]
          rw [show Fin.cast (Nat.add_assoc a b c).symm ((j.natAdd b).natAdd a)=j.natAdd (a+b)
            from Fin.ext (by simp; omega),append_right_cell])

end BHPT.SmallCore
