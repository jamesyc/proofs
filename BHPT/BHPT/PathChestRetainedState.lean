module
public import BHPT.PathChestLayerLedger

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! The working graph is related to the *original* graph at every
stage. Previous tolls are not accumulated: only the last toll can
hit the current layer. -/
variable {s : Scale}

structure Working (E X : ArcStock b) (M : List (Fin b)) : Prop where
  sub : X ⊆ E
  simple : X.Nodup
  valid : Valid X
  balance : Balanced X
  core : onCore (sites M) X

structure Arrival (s : Scale) (E X : ArcStock b) (M : List (Fin b)) (p : Rat) : Prop
    extends Working E X M where
  receive : ∀ L ⊆ M, L.Nodup → M.length ≤ 2*s.a*L.length →
    Regular E M L p s.fine → Regular X M L p s.tol

structure Current (s : Scale) (E X : ArcStock b) (M I O : List (Fin b)) (p : Rat) : Prop
    extends Working E X M where
  left : Regular X M I p s.tol
  right : Regular X M O p s.tol
  clean : Held E X I

theorem Arrival.current (m : s.Calibrated p) (l : Layer E s.a s.m p s.fine M I O)
    (g : Arrival s E X M p) (h : Held E X I) : Current s E X M I O p := by
  have y := List.nodup_append.mp (l.step.part.symm.nodup l.simple)
  exact ⟨g.toWorking,g.receive _ l.step.sub y.1 l.step.ratio l.inner,
    g.receive _ (order_O l) y.2.1 (order_length l m.base) l.outer,h⟩

theorem Current.fine (m : s.Calibrated p) (l : Layer E s.a s.m p s.fine M I O)
    (h : Current s E X M I O p) :
    Regular X I I p (s.ρ*s.tol) :=
  h.clean.precise h.sub (l.inner.restrict l.step.sub) (part l).nd m.deeper

theorem Current.arrive (m : s.Calibrated p) (l : Layer E s.a s.m p s.fine M I O)
    (h : Current s E X M I O p) (next : SmallPart s.a I Z)
    (result : Descent (s.view X I O p) Z D (s.toll I O) Y) :
    Arrival s E Y I p ∧ Held E Y Z := by
  obtain ⟨sub,R,pay,cost⟩ := h.clean.debit result h.sub
  have c := m.checked X (scale_size m l) next
  refine ⟨⟨⟨sub,result.distinct,result.valid,result.balance,result.core⟩,?_⟩,
    h.clean.move result next.sub⟩
  intro L ss n z reg
  exact transfer pay sub cost (m.toll_nonneg I O) ss n reg (c.transport m z)

theorem Working.on_full (g : Working E X M) (l : (I++O).Perm M) :
    onCore (sites (I++O)) X := by
  intro x h
  have q := g.core _ h
  exact ⟨sub_sites l.symm.subset q.1,sub_sites l.symm.subset q.2⟩

theorem Current.split (m : s.Calibrated p) (l : Layer E s.a s.m p s.fine M I O)
    (X : ArcStock b) : Split (s.view X I O p) :=
  ⟨l.step.part.symm.nodup l.simple,
    Rat.natCast_le_natCast.mpr (scale_size m l).left⟩

end BHPT.PathCase.Engine.Cascade
