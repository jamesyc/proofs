module
public import BHPT.SmallCoreAssistedLargeConcrete
public import BHPT.SmallCoreExceptionalSingleHistory
public import BHPT.SmallCoreExceptionalCyclicNative
public import BHPT.SmallCoreAssistedNativeEmptyRows

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {U : List (Fin (m+1+p))} {b K q J : Nat}
  (M : AuxMenu Z.exceptionalFamily U n b K q p J)

abbrev crossHits {w : Nat} (L P : List (Fin w)) (e : Edge w) : Prop :=
  (∃ x∈L,endpoint e x) ∧ (∃ x∈P,endpoint e x)

private theorem endpoint_scope {w : Nat} {e : Edge w} {x y : Fin w}
    (nx : x≠y) (ex : endpoint e x) (ey : endpoint e y) :
    (e.low=x ∧ e.high=y) ∨ (e.low=y ∧ e.high=x) := by
  unfold endpoint at *
  grind

theorem avoid_other_group {w : Nat} {A B P : List (Fin w)}
    (aP : ∀ x∈A,x∉P) (bP : ∀ x∈B,x∉P) (sep : ∀ x∈A,x∉B)
    {e : Edge w} (a : crossHits A P e) : ¬crossHits B P e := by
  rintro ⟨⟨y,yB,ey⟩,⟨_,_,_⟩⟩
  obtain ⟨⟨x,xA,ex⟩,⟨z,zP,ez⟩⟩ := a
  have nx : x≠z := fun h => aP x xA (h.symm ▸ zP)
  have noX := sep x xA
  have noY := bP y yB
  have possible := endpoint_scope nx ex ez
  unfold endpoint at ey
  grind

private theorem other_group_disjoint (a c : AuxKind) (different : a≠c) :
    ∀ x∈M.labelList a,x∉M.labelList c := by
  intro x one other
  exact different (((M.in_group x a).mp one).2.symm.trans ((M.in_group x c).mp other).2)

theorem name_endpoints {w : Nat} {x y : Fin w} {e : Edge w}
    (ne : x≠y) (eq : e.val=Orientation.name (x,y)) :
    endpoint e x ∧ endpoint e y := by
  have h : e=Edge.ofDistinct x y ne := Subtype.ext (eq.trans (Leaf.name_ofDistinct ne).symm)
  rw [h,Edge.ofDistinct]
  unfold endpoint
  split <;> simp [Edge.low,Edge.high]

/-- Exact membership in one original auxiliary serial cut. -/
theorem single_payment_exact {L : List (Fin (m+1+p))} {E : List (Edge (m+1+p))}
    (S : Z.SingleHistory M L E) (apart : ∀ x∈L,x∉Z.exceptionPassive) : ∀ e,e∈E↔crossHits L Z.exceptionPassive e := by
  intro e
  induction S with
  | nil => simp [crossHits]
  | @add x L E hx s kept source sub nd fresh lo hi rest ih =>
    constructor
    · intro em
      rcases List.mem_append.mp em with now|later
      · obtain ⟨ex,y,yh,ey⟩ := s.atOwner e now
        exact ⟨⟨x,List.mem_cons_self,ex⟩,⟨y,yh,ey⟩⟩
      · obtain ⟨⟨z,zh,ez⟩,h⟩ := (ih (fun _ hm => apart _ (List.mem_cons_of_mem _ hm))).mp later
        exact ⟨⟨z,List.mem_cons_of_mem _ zh,ez⟩,h⟩
    · rintro ⟨⟨z,zh,ez⟩,⟨y,yh,ey⟩⟩
      rcases List.mem_cons.mp zh with rfl|later
      · obtain ⟨a,am,ax,ay⟩ := s.paidHead y yh
        have ne : z≠y := fun heq => apart z List.mem_cons_self (heq.symm ▸ yh)
        have same : a=e := by
          have an := a.property
          have en := e.property
          change a.low.val<a.high.val at an
          change e.low.val<e.high.val at en
          rcases endpoint_scope ne ax ay with ⟨u,v⟩|⟨u,v⟩ <;>
          rcases endpoint_scope ne ez ey with ⟨c,d⟩|⟨c,d⟩ <;>
            first | exact Subtype.ext (Prod.ext (u.trans c.symm) (v.trans d.symm))
                  | rw [u,v] at an; rw [c,d] at en; omega
        exact List.mem_append_left _ (same ▸ am)
      · exact List.mem_append_right _ ((ih (fun _ hm => apart _ (List.mem_cons_of_mem _ hm))).mpr ⟨⟨z,later,ez⟩,⟨y,yh,ey⟩⟩)

end BHPT.SmallCore.Regular.Layout
