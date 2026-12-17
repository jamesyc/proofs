module
public import BHPT.PathChestRetainedState

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! One full descent with a simultaneous list of optional
measurements. The certificate records which *actual* nonnegative
fractional solution was used. -/
variable {s : Scale}

/-- Extra information retained from the initial matching. -/
def Receipt (s : Scale) (v : Data b) (D : List (Trio b))
    (menus : List (Check b)) : Prop :=
  ∃ split : Split v, ∃ IO OI U W, ∃ a : Damped v s.k s.t IO OI U W,
    ∀ q ∈ menus, Small (s.billSize v.I v.O)
      (recorded D q - predicted (Round.sheet split a.density) q)

theorem settle_layer (m : s.Calibrated p) (l : Layer E s.a s.m p s.fine M I O)
    (h : Current s E X M I O p) (next : SmallPart s.a I Z)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (I++O) q)
    (extra : menus.length ≤ (I++O).length^9) :
    ∃ D Y, Descent (s.view X I O p) Z D (s.toll I O) Y ∧
      Receipt s (s.view X I O p) D menus := by
  obtain ⟨IO,OI,U,W,a⟩ := build_damped l m.base m.nonempty m.big m.density m.thick
    m.rate m.thin h.valid h.simple h.balance h.core h.left h.right (h.fine m l)
  have shape := scale_size m l
  have cut := m.checked X shape next
  have size := Nat.le_trans (Nat.le_trans m.starts l.ample)
    (by simp : I.length ≤ (I++O).length)
  have f := Current.split m l X
  obtain ⟨D,Y,H,g⟩ := relative_cover f a h.valid h.simple h.balance
    ⟨Rat.le_of_lt m.rate,m.thin⟩ next.nd m.big m.cost size menus safe extra
    m.gap (permute l.step.part.symm h.left) (h.on_full l.step.part) cut.supply cut.room
  exact ⟨D,Y,H,⟨f,IO,OI,U,W,a,g⟩⟩

/-- A tiled stock with the final core not yet paid. -/
def Leaves (X : ArcStock b) (V : List (Fin b)) : Prop :=
  ∃ P Y, Tiled P ∧ (P ++ Y).Perm X ∧ onCore (sites V) Y

theorem rest_of_core (h : Descent v Z D d X) (done : Leaves X V) :
    Leaves (residual v.E D) V := by
  obtain ⟨B,u,f⟩ := h.rest
  obtain ⟨P,Y,t,a,c⟩ := done
  refine ⟨B++P,Y,u.add t,?_,c⟩
  rw [List.append_assoc]
  exact (a.append_left _).trans f

theorem full_of_core (h : Descent v Z D d X) (done : Leaves X V) : Leaves v.E V := by
  obtain ⟨B,u,f⟩ := h.full
  obtain ⟨P,Y,t,a,c⟩ := done
  refine ⟨bill D++B++P,Y,((paid D).add u).add t,?_,c⟩
  rw [List.append_assoc]
  exact (a.append_left _).trans f

end BHPT.PathCase.Engine.Cascade
