module
public import BHPT.PathChestProbeGateInventory

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}


/-- A caller turns the J0 slot probe on in D (where its immutable
guest can be charged) and off in E (where J0 masks are fixed). -/
def tap (L : SideLayout b) (owner : Fin j→Option (Fin m)) (n : Nat) :
    Literal b j → Wire (hostOrder b) m n (Fin b)
  | .side p => spoke m n (FStock.named L p.plus p.base)
      (FStock.named L p.plus) (FStock.embed L p.plus).injective
  | .cross x true => spoke m n (L.left.toFun x) L.right.toFun L.right.injective
  | .cross x false => spoke m n (L.right.toFun x) L.left.toFun L.left.injective
  | .mask i s => match owner i with
    | some t => row n t (FStock.named L s) (FStock.embed L s).injective
    | none => Wire.skip m n _ L.special
  | .task _ => Wire.skip m n _ L.special

theorem position_eq {a c : Bool} {x y : Fin b}
    (e : FStock.named L a x=FStock.named L c y) : x=y := by
  cases a <;> cases c
  · exact L.left.injective e
  · exact False.elim (L.separate x y e)
  · exact False.elim (L.separate y x e.symm)
  · exact L.right.injective e

theorem tag_line (L : SideLayout b) (owner : Fin j→Option (Fin m))
    (n : Nat) (c : Role) (p : Site b) (i : Fin b) :
    ∃ a u,(tap L owner n (aimed c p)).contact i =
      line m n (FStock.named L a p.2) (FStock.named L u i) := by
  rcases p with ⟨r,z⟩
  cases c <;> cases r <;>
    first | exact ⟨false,true,rfl⟩ | exact ⟨true,false,rfl⟩ |
      exact ⟨false,false,rfl⟩ | exact ⟨true,true,rfl⟩

end BHPT.PathCase.StageG
