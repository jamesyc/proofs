module
public import BHPT.PathChestTowerTiling

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! An exact tiling of the original oriented stock, with all
first-level observational receipts still referring to its actual
payment. No asymptotic stopping condition or rest-decomposition
predicate is assumed at the bottom of the induction. -/

variable {s : Scale}

theorem opening_state (m : s.Calibrated p)
    (g : Vortex E s.a s.m s.T p M I O V A R) (where_ : onCore (sites M) E) :
    Current s E R M I O p := by
  have h := g.openGraph.rest
  have sub : R ⊆ E := fun _ x => g.openGraph.exact.subset (List.mem_append_right _ x)
  exact ⟨⟨sub,h.2.1,h.1,h.2.2,fun f hf => where_ f (sub hf)⟩,
    g.currentInner.weaken m.initial,g.currentOuter.weaken m.initial,
    fun e h => g.openGraph.keep (rim_iff.mp h).1
      (rim_iff.mp h).2.1 (rim_iff.mp h).2.2⟩

theorem cascade (m : s.Calibrated p)
    (g : Vortex E s.a s.m s.T p M I O V A R) (where_ : onCore (sites M) E)
    (menus : List (Check b)) (safe : ∀ q ∈ menus, Clean (I++O) q)
    (extra : menus.length ≤ (I++O).length^9) :
    ∃ D, Completion E D ∧ Receipt s (s.view R I O p) D menus := by
  have first := opening_state m g where_
  obtain ⟨Z,small,solve⟩ := down_tower m g.rest
  obtain ⟨D,Y,f,obs⟩ := settle_layer m g.first first small menus safe extra
  have h := first.arrive m g.first small f
  exact ⟨D,settle_core g.openGraph f (solve _ h.1 h.2),obs⟩

theorem physical {j : Nat} {C : Chest b j} {L : Direction b}
    (frame : C.Frame L) (m : s.Calibrated p)
    (g : Vortex (full C L) s.a s.m s.T p (List.finRange b) I O V A R) :
    ∃ T, C.Physical T := by
  have loc : onCore (sites (List.finRange b)) (full C L) := by
    intro e _
    simp [at_site]
  obtain ⟨_,c,_⟩ := cascade m g loc [] (by simp) (by simp)
  exact physical_recover frame c.tiled

end BHPT.PathCase.Engine.Cascade
