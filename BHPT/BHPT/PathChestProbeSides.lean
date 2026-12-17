module
public import BHPT.PathChestProbePanelTarget

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


theorem count_permutation {α : Type} (A B : List α) (h : A.Perm B) (f : α→Int) :
    (A.map f).sum=(B.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b L => simp [Int.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem same_charge (s : Fin (hostOrder b)→Bool) (u z : Bool)
    (a : Edge.Embedding b (hostOrder b)) (h : ∀ i,s (a.toFun i)=u)
    (E : List (Edge b)) :
    edgeDiag s (E.map (Edge.map a)) z = if u=z then (E.length:Int) else 0 := by
  have step (e : Edge b) :
      EFlip.diagonal z (s (Edge.map a e).low) (s (Edge.map a e).high) =
        if u=z then 1 else 0 := by
    unfold Edge.map Edge.ofDistinct
    split <;> simp [Edge.low,Edge.high,EFlip.diagonal,h]
  induction E with
  | nil => simp [edgeDiag]
  | cons e E ih =>
    unfold edgeDiag at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,step,List.length_cons]
    split <;> omega

theorem cross_charge (s : Fin (hostOrder b)→Bool) (z : Bool)
    (sl : ∀ i,s (L.left.toFun i)=false) (sr : ∀ i,s (L.right.toFun i)=true)
    (E : List (Fin b×Fin b)) :
    edgeDiag s (E.map L.arc) z = 0 := by
  have step (e : Fin b×Fin b) :
      EFlip.diagonal z (s (L.arc e).low) (s (L.arc e).high) = 0 := by
    unfold SideLayout.arc Edge.ofDistinct
    split <;> cases z <;> simp [Edge.low,Edge.high,EFlip.diagonal,sl,sr]
  induction E with
  | nil => rfl
  | cons e E ih =>
    unfold edgeDiag at ih ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,step,Int.add_zero]

end BHPT.PathCase.StageG
