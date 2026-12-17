module
public import BHPT.PathChestSourceDensities

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

open SmallCore

def task (S : List (Fin j × Fin b)) (s : Fin j) (z : Fin b) :=
  decide ((s,z) ∈ S)

def vacant (L : SideLayout b) (M : Fin j → List (Fin (hostOrder b)))
    (u : Bool) (s : Fin j) (z : Fin b) := decide (FStock.named L u z ∉ M s)

noncomputable def beforeBit (L : SideLayout b) (G : Graph (hostOrder b))
    (S : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b))) :
    Literal b j → Fin b → Bool
  | .side p => fun z => AdjBit G (FStock.named L p.plus p.base) (FStock.named L p.plus z)
  | .cross x true => fun z => AdjBit G (L.left.toFun x) (L.right.toFun z)
  | .cross x false => fun z => AdjBit G (L.right.toFun x) (L.left.toFun z)
  | .mask s t => vacant L M t s
  | .task s => task S s

noncomputable def beforeCount (L : SideLayout b) (G : Graph (hostOrder b))
    (S : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (w : List (Literal b j)) :=
  (List.finRange b).countP (condition (w.map (beforeBit L G S M)))

theorem actual_before (q : J.FReceipt G L S M) (w : List (Literal b j)) :
    beforeCount L G S M w = q.terminal.sourceCount G w := by
  have eq : beforeBit L G S M = q.terminal.sourceBit G := by
    funext x z
    cases x with
    | side => rfl
    | cross _ u => cases u <;> rfl
    | mask => simp only [beforeBit,FStock.sourceBit,FStock.openFull,vacant,q.kept]
    | task => simp only [beforeBit,FStock.sourceBit,FStock.requested,task,q.pending]
  unfold beforeCount FStock.sourceCount
  rw [eq]

def rate (side : Bool → Rat) (cross : Rat) (δ : Role → Rat) : Literal b j → Rat
  | .side p => side p.plus
  | .cross _ _ => cross
  | .mask _ false => δ .x
  | .mask _ true => δ .y
  | .task _ => δ .z

def predict (f : Literal b j → Rat) : List (Literal b j) → Rat
  | [] => b
  | a::w => f a * predict f w

def sourcePrice (L : SideLayout b) (G : Graph (hostOrder b)) (δ : Role → Rat) :=
  rate (b:=b) (j:=j) (sideRate L G) (crossRate L G) δ

def targetPrice (p : Rat) (δ : Role → Rat) :=
  rate (b:=b) (j:=j) (fun _ => 2*p) p δ

end BHPT.PathCase.StageG
