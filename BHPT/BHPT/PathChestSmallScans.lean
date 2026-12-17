module
public import BHPT.PathChestEdgeScans

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z : Rat}

theorem cross_read (F : FStock L j) (s : Bool) (x : Fin b) :
    F.sideDegree s x = F.fullCount [.cross x (!s)] := by
  classical
  cases s
  · change ((List.finRange b).countP fun i => decide
        (F.residual.Adj (L.left.toFun x) (L.right.toFun i))) = _
    unfold FStock.fullCount
    apply congrArg (fun f => (List.finRange b).countP f)
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [FStock.literalFull]
  · change ((List.finRange b).countP fun i => decide
        (F.residual.Adj (L.left.toFun i) (L.right.toFun x))) = _
    unfold FStock.fullCount
    apply congrArg (fun f => (List.finRange b).countP f)
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [FStock.literalFull]

theorem pair_read (F : FStock L j) (s : Bool) (x y : Fin b) :
    F.sidePairCount s x y = F.fullCount (twoEdges s x y) := by
  classical
  unfold FStock.sidePairCount FStock.fullCount
  apply congrArg (fun f => (List.finRange b).countP f)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [twoEdges,FStock.literalFull]

theorem Measured.cross (h : Measured F p δ z) (s : Bool) (x : Fin b) :
    Near (F.sideDegree s x) (p*b) z := by
  rw [cross_read]
  exact h _ (required_cross s x)

theorem Measured.pair (h : Measured F p δ z) (s : Bool) (x y : Fin b) (e : x ≠ y) :
    Near (F.sidePairCount s x y) (2*p*(2*p*b)) z := by
  rw [pair_read]
  exact h _ (required_two s x y e)

end BHPT.PathCase.StageG
