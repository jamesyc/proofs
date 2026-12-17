module
public import BHPT.PathChestTarget

@[expose] public section

/-! The entire nested and protected original graph, independent
of later outer-triangle choices. Each of the two restrictions in
the first step has the post-reservation estimates, and the inner
edges remain untouched. -/

namespace BHPT.PathCase.Engine
variable {b a m t j k : Nat} {E A R : ArcStock b}
  {M I O V : List (Fin b)} {p : Rat}

/-- Statements for the untouched nested graph and the actual
first working graph are deliberately separate. -/
structure Vortex (E : ArcStock b) (a m t : Nat) (p : Rat)
    (M I O V : List (Fin b)) (A R : ArcStock b) : Prop where
  first : Layer E a m p (2*(t:Rat)⁻¹) M I O
  rest : Tower E a m p (2*(t:Rat)⁻¹) I V
  openGraph : Opening E (sites V) I A R
  nextIntact : ∀ e ∈ E, e.1 ∈ sites I → e.2 ∈ sites I → e ∈ R
  currentInner : Regular R M I p (3*(t:Rat)⁻¹)
  currentOuter : Regular R M O p (3*(t:Rat)⁻¹)

theorem split_graph (ok : Valid E) (nd : E.Nodup) (balance : Balanced E)
    (ha : 4*k ≤ a) (kp : 0 < k) (ht : 2 ≤ t) (min : bottomOrder a t ≤ m)
    (hp : 0 ≤ p ∧ p ≤ 1) (simple : M.Nodup) (big : engineCut a m t k ≤ M.length)
    (rich : Reach E (M.length/k)) (density : Regular E M M p (t:Rat)⁻¹) :
    ∃ I O V A R, Vortex E a m t p M I O V A R := by
  have size : 2*a*m ≤ M.length := by unfold engineCut at big; omega
  have low : 4 ≤ a := by omega
  obtain ⟨I,O,V,f,w⟩ := build_tower low ht min hp simple size density
  have inside (z) (hz : z ∈ sites V) : z.2 ∈ I := w.last.1 (at_site.mp hz)
  obtain ⟨A,R,v⟩ := reserve ok nd balance rich _ (site_nd w.last.2.1) I
    inside (first_room ha kp big f w)
  have cost := first_cost low big f w
  have parts := f.step.prepare simple
  refine ⟨I,O,V,A,R,f,w,v,fun e m x y => v.keep m (at_site.mp x) (at_site.mp y),
    v.annulus parts.1 f.inner (by omega) cost.1,
    v.annulus parts.2.1 f.outer (by omega) cost.2⟩

def vortexCut (a m t k : Nat) := engineCut a (max m (bottomOrder a t)) t k

/-- The bottom size m may be the maximum of any finite list of
separate cutoffs needed at later stages. No eventual-choice
operation is used to obtain the threshold. -/
theorem oriented_tower {C : Chest b j} {A : Direction b} (f : C.Frame A)
    (ha : 4*k ≤ a) (kp : 0 < k) (ht : 2 ≤ t) (hp : 0 ≤ p ∧ p ≤ 1)
    (big : vortexCut a m t k ≤ b)
    (rich : Reach (full C A) (b/k))
    (density : Regular (full C A) (List.finRange b) (List.finRange b) p (t:Rat)⁻¹) :
    ∃ I O V B R, Vortex (full C A) a (max m (bottomOrder a t)) t p
      (List.finRange b) I O V B R := by
  apply split_graph (valid_full f) (simple_full f) (balanced_full f) ha kp ht
    (Nat.le_max_right ..) hp (List.nodup_finRange _) _ _ density
  · rw [List.length_finRange];exact big
  · rw [List.length_finRange];exact rich

end BHPT.PathCase.Engine
