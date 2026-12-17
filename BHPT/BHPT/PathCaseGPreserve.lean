module
public import BHPT.PathCaseGTests
public import BHPT.PathCaseFDelete

@[expose] public section

/-! Transfer Stage-E tests to the true F leftover by bounded deletion.
The masks and length-three duties are frozen J0 data. No estimate is
conditioned on which deterministic eleven-edge paths are later chosen. -/

namespace BHPT.PathCase.FStock
open Engine SmallCore
variable {b j g : Nat} {L : SideLayout b} (F : FStock L j)

noncomputable def sourceBit (G : Graph (hostOrder b)) : Literal b j→Fin b→Bool
  | .side p => fun z => AdjBit G (named L p.plus p.base) (named L p.plus z)
  | .cross x true => fun z => AdjBit G (L.left.toFun x) (L.right.toFun z)
  | .cross x false => fun z => AdjBit G (L.right.toFun x) (L.left.toFun z)
  | .mask s t => F.openFull t s
  | .task s => F.requested s

noncomputable def sourceCount (G : Graph (hostOrder b)) (W : List (Literal b j)) : Nat :=
  (List.finRange b).countP (condition (W.map (F.sourceBit G)))

theorem sourceBit_spec (z : Fin b) (q : Literal b j) :
    F.sourceBit F.residual q z=true ↔ F.literalFull z q := by
  cases q with
  | side p => exact adjBit_true ..
  | cross x d =>
    cases d
    · exact (adjBit_true ..).trans ⟨F.residual.adj_symm,F.residual.adj_symm⟩
    · exact adjBit_true ..
  | mask s p => simp [sourceBit,literalFull,openFull]
  | task s => simp [sourceBit,literalFull,requested]

theorem fullCount_source (W : List (Literal b j)) : F.fullCount W=F.sourceCount F.residual W := by
  classical
  unfold fullCount sourceCount
  apply congrArg (fun f => (List.finRange b).countP f)
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,condition,List.all_map,List.all_eq_true,Function.comp_def,sourceBit_spec]

private theorem edit_injective (G : Graph (hostOrder b)) (P : List (Edge (hostOrder b)))
    (a : Fin (hostOrder b)) (l : Edge.Embedding b (hostOrder b)) :
    edits (List.finRange b) (fun z => AdjBit G a (l.toFun z))
      (fun z => AdjBit (GraphRemainder G P) a (l.toFun z))≤edgeIncidence a P := by
  have n : ((List.finRange b).map l.toFun).Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange _).imp (fun hn e => hn (l.injective e)))
  have q := degree_edits G P a ((List.finRange b).map l.toFun) n
  unfold edits at q ⊢
  rw [List.countP_map] at q
  exact q

/-- The actual F debit of one test factor. Frozen guest masks and duties
cannot be debited by physical payment. -/
def literalDebit (P : List (Edge (hostOrder b))) : Literal b j → Nat
  | .side p => edgeIncidence (named L p.plus p.base) P
  | .cross x true => edgeIncidence (L.left.toFun x) P
  | .cross x false => edgeIncidence (L.right.toFun x) P
  | .mask _ _ | .task _ => 0

private theorem literal_edit (G : Graph (hostOrder b)) (P : List (Edge (hostOrder b)))
    (t : Literal b j) :
    edits (List.finRange b) (F.sourceBit G t) (F.sourceBit (GraphRemainder G P) t) ≤
      literalDebit (L:=L) P t := by
  cases t with
  | side p =>
    exact edit_injective G P (named L p.plus p.base) (embed L p.plus)
  | cross x b =>
    cases b
    · exact edit_injective G P (L.right.toFun x) L.left
    · exact edit_injective G P (L.left.toFun x) L.right
  | mask g s => simp [sourceBit,edits,literalDebit]
  | task g => simp [sourceBit,edits,literalDebit]

private theorem literal_anti (G : Graph (hostOrder b)) (P : List (Edge (hostOrder b)))
    (t : Literal b j) (x : Fin b) :
    F.sourceBit (GraphRemainder G P) t x = true → F.sourceBit G t x = true := by
  have adj (a z : Fin (hostOrder b)) :
      AdjBit (GraphRemainder G P) a z = true → AdjBit G a z = true := by
    rw [adjBit_true,adjBit_true]
    rintro ⟨e,he,es⟩
    exact ⟨e,(Hall.mem_without.mp he).1,es⟩
  cases t with
  | side p => exact adj _ _
  | cross y side => cases side <;> exact adj _ _
  | mask _ _ | task _ => exact id

theorem sourceCount_delete_exact (G : Graph (hostOrder b)) (P : List (Edge (hostOrder b)))
    (W : List (Literal b j)) :
    F.sourceCount (GraphRemainder G P) W ≤ F.sourceCount G W ∧
      F.sourceCount G W ≤ F.sourceCount (GraphRemainder G P) W +
        (W.map (literalDebit (L:=L) P)).sum := by
  refine ⟨?_,?_⟩
  · unfold sourceCount
    apply List.countP_mono_left
    intro x _ h
    simp only [condition,List.all_map,Function.comp_def,List.all_eq_true] at h ⊢
    exact fun t ht => F.literal_anti G P t x (h t ht)
  · let I := W.map fun t => (F.sourceBit G t,F.sourceBit (GraphRemainder G P) t)
    have q : (I.map fun t => edits (List.finRange b) t.1 t.2).sum ≤
        (W.map (literalDebit (L:=L) P)).sum := by
      simp only [I,List.map_map,Function.comp_def]
      induction W with
      | nil => simp
      | cons t W ih =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (F.literal_edit G P t) ih
    have e := Nat.le_trans (pattern_change (List.finRange b) I).1 (Nat.add_le_add_left q _)
    simpa only [sourceCount,I,List.map_map,Function.comp_def] using e

theorem sourceCount_delete (G : Graph (hostOrder b)) (P : List (Edge (hostOrder b)))
    (W : List (Literal b j)) (d : Nat) (cap : ∀ x,edgeIncidence x P≤d) :
    F.sourceCount G W ≤ F.sourceCount (GraphRemainder G P) W+W.length*d ∧
      F.sourceCount (GraphRemainder G P) W ≤ F.sourceCount G W+W.length*d := by
  have sum : (W.map (literalDebit (L:=L) P)).sum ≤ W.length*d := by
    induction W with
    | nil => simp
    | cons t W ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have ht : literalDebit (L:=L) P t ≤ d := by
        cases t with
        | side p => exact cap _
        | cross x s => cases s <;> exact cap _
        | mask _ _ | task _ => exact Nat.zero_le _
      omega
  have e := F.sourceCount_delete_exact G P W
  exact ⟨Nat.le_trans e.2 (Nat.add_le_add_left sum _),by omega⟩

private theorem bit_same_edges {G H : Graph (hostOrder b)} (P : G.edges.Perm H.edges)
    (t : Literal b j) (z : Fin b) : F.sourceBit G t z=F.sourceBit H t z := by
  have a (x y) : AdjBit G x y=AdjBit H x y := by
    apply Bool.eq_iff_iff.mpr
    rw [adjBit_true,adjBit_true]
    constructor <;> rintro ⟨e,m,q⟩
    · exact ⟨e,P.subset m,q⟩
    · exact ⟨e,P.symm.subset m,q⟩
  cases t with
  | side p => exact a _ _
  | cross x s => cases s <;> exact a _ _
  | mask g s => rfl
  | task g => rfl

theorem sourceCount_perm {G H : Graph (hostOrder b)} (P : G.edges.Perm H.edges)
    (W : List (Literal b j)) : F.sourceCount G W=F.sourceCount H W := by
  unfold sourceCount condition
  apply congrArg (fun f => (List.finRange b).countP f)
  funext z
  simp only [List.all_map,Function.comp_def,F.bit_same_edges P]

private theorem true_remainder {G H : Graph (hostOrder b)} (W : List (Edge (hostOrder b)))
    (p : G.edges.Perm (H.edges++W)) : H.edges.Perm (GraphRemainder G W).edges := by
  have nd := p.nodup_iff.mp G.nodup
  apply (List.perm_ext_iff_of_nodup H.nodup (GraphRemainder G W).nodup).mpr
  intro a
  change a∈H.edges ↔ a∈Hall.without G.edges W
  rw [Hall.mem_without,p.mem_iff,List.mem_append]
  constructor
  · intro m
    exact ⟨.inl m,fun t => (List.nodup_append.mp nd).2.2 a m a t rfl⟩
  · rintro ⟨m,q⟩
    exact m.resolve_right q

/-- The actual Stage F packing can only decrease the frozen mixed
census. Its debit is the sum of incident edges at the physical factors'
roots, with zero charge to frozen guest factors. -/
theorem preserve_routes_exact (G : Graph (hostOrder b)) (U : List (FRoute G g))
    (stock : G.edges.Perm (F.residual.edges++FRoute.usage U))
    (W : List (Literal b j)) :
    F.fullCount W ≤ F.sourceCount G W ∧
      F.sourceCount G W ≤ F.fullCount W +
        (W.map (literalDebit (L:=L) (FRoute.usage U))).sum := by
  rw [F.fullCount_source,F.sourceCount_perm (true_remainder (FRoute.usage U) stock)]
  exact F.sourceCount_delete_exact G _ W

/-- Actual paid eleven-edge paths, with true per-guest injectivity,
move the count by at most 2 times the number of J1 guests per
physical factor. It is sound to count *all* factors, including the
unchanged mask and request factors, for this coarse bound. -/
theorem preserve_routes (G : Graph (hostOrder b)) (U : List (FRoute G g))
    (fresh : U.Pairwise FRoute.separate) (stock : G.edges.Perm (F.residual.edges++FRoute.usage U))
    (W : List (Literal b j)) :
    Near (F.fullCount W) (F.sourceCount G W) ((2*g*W.length:Nat):Rat) := by
  have B := F.sourceCount_delete G (FRoute.usage U) W (2*g) (FRoute.damage U fresh)
  rw [fullCount_source,F.sourceCount_perm (true_remainder (FRoute.usage U) stock)]
  constructor
  · have e := Rat.natCast_le_natCast.mpr B.2
    rwa [Rat.natCast_add,Nat.mul_comm W.length] at e
  · have e := Rat.natCast_le_natCast.mpr B.1
    rwa [Rat.natCast_add,Nat.mul_comm W.length] at e

theorem calibrated_word (G : Graph (hostOrder b)) (U : List (FRoute G g))
    (fresh : U.Pairwise FRoute.separate) (stock : G.edges.Perm (F.residual.edges++FRoute.usage U))
    (W : List (Literal b j)) (targetE targetF own shift budget : Rat)
    (pre : Near (F.sourceCount G W) targetE own) (shifted : Near targetE targetF shift)
    (enough : ((2*g*W.length:Nat):Rat)+own+shift≤budget) :
    Near (F.fullCount W) targetF budget :=
  (((F.preserve_routes G U fresh stock W).combine pre).combine shifted).grow enough

end BHPT.PathCase.FStock
