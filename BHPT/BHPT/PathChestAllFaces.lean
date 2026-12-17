module
public import BHPT.PathChestResidual

@[expose] public section

/-! Every small balanced signed demand on the three outer and
six crossing rectangles has a controlled signed triangle lift.
All triangles used are real and have at most one inner vertex. -/
namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {E : ArcStock b} {I O M : List (Fin b)}
  {H F B : Sheets b} {u e : Rat}

def lastRate (e u : Rat) := liftRate (e+starRate e u) u

structure AllFaces (E : ArcStock b) (I O : List (Fin b)) (H F B : Sheets b)
    (e u : Rat) (U : Pages b) (W : Volume b) : Prop where
  crossing : Leaves E I O F B (starRate e u) U
  outside : Lifting E O (advanced I H U .x) (advanced I H U .y)
    (advanced I H U .z) (lastRate e u) W

theorem all_faces (v : Valid E) (q : Rich E M O u) (i : I ⊆ M) (o : O ⊆ M)
    (op : 0 < mass O) (weak : mass I ≤ mass O) (u0 : 0 ≤ u) (e0 : 0 ≤ e)
    (h : Routed E I O H F B e) :
    ∃ U W, AllFaces E I O H F B e u U W := by
  obtain ⟨U,s⟩ := h.crossings v q i o op u0 e0
  have d0 : 0 ≤ starRate e u := Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.mul_nonneg u0 e0)) (Rat.mul_nonneg u0 u0)
  have r := s.remaining h op weak d0
  obtain ⟨W,w⟩ := three_projections v q o op u0 (Rat.add_nonneg e0 d0)
    (s.balanced h.balance) (r .x) (r .y) (r .z)
  exact ⟨U,W,s,w⟩

end BHPT.PathCase.Engine
