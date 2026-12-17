module
public import BHPT.PathChestSettledMenu

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b : Nat} {E X Y R A : ArcStock b} {M I O Z V L : List (Fin b)}
  {p d e q : Rat} {D : List (Trio b)} {v : Data b}

/-! Iterate at arbitrary depth, always retaining the successor's
entire internal graph. The protected set at a level is determined by
the *next* split in the fixed tower, not by the random matching. -/

variable {s : Scale}

theorem down_tower (m : s.Calibrated p)
    (w : Tower E s.a s.m p s.fine M V) :
    ∃ Z, SmallPart s.a M Z ∧
      ∀ X, Arrival s E X M p → Held E X Z → Leaves X V := by
  induction w with
  | bottom M _ _ _ =>
    exact ⟨[],empty _ _,fun X h _ =>
      ⟨[],X,Tiled.empty,.refl _,h.core⟩⟩
  | @more M I O V first _ ih =>
    obtain ⟨Z,small,solve⟩ := ih
    refine ⟨I,part first,?_⟩
    intro X h held
    have now := h.current m first held
    obtain ⟨D,Y,f,_⟩ := settle_layer m first now small [] (by simp) (by simp)
    have travel := now.arrive m first small f
    exact full_of_core f (solve _ travel.1 travel.2)

/-- Keep the actual first list distinguished: its projections can
be read back after all other triangles have been added. -/
def Completion (E : ArcStock b) (D : List (Trio b)) :=
  ∃ R, Tiled R ∧ (bill D ++ R).Perm E

theorem Completion.tiled (q : Completion E D) : Tiled E := by
  obtain ⟨R,t,h⟩ := q
  exact ((paid _).add t).perm h

theorem protect_receipt {core : List (Site b)} {ban : List (Fin b)}
    (start : Opening E core ban A R)
    (cover : (bill D ++ X ++ Y).Perm R) (sa : Tiled X) (ins : onCore core Y) :
    Completion E D := by
  have p := start.exact
  have f : (bill D ++ X ++ (A ++ Y)).Perm E := by
    have g := List.perm_append_comm_assoc (bill D ++ X) A Y
    exact g.trans ((cover.append_left _).trans p)
  have nd := (List.nodup_append.mp (f.symm.nodup start.simple)).2.1
  have ok : Valid (A++Y) := fun _ h => start.valid _ (f.subset (List.mem_append_right _ h))
  have g := Balanced.remaining (start.balanced.perm f.symm) ((paid _).add sa).balanced
  have t := start.universal.finish (.refl _) ok nd g ins
  exact ⟨X ++ (A++Y),sa.add t,by rwa [List.append_assoc] at f⟩

theorem settle_core {ban : List (Fin b)}
    (start : Opening E (sites V) ban A v.E)
    (h : Descent v Z D d X) (done : Leaves X V) :
    Completion E D := by
  obtain ⟨B,u,f⟩ := h.full
  obtain ⟨P,Y,t,a,c⟩ := done
  have q : (bill D ++ B ++ P ++ Y).Perm v.E := by
    rw [List.append_assoc (bill D ++ B)]
    exact (a.append_left _).trans f
  rw [List.append_assoc (bill D) B P] at q
  exact protect_receipt start q (u.add t) c

end BHPT.PathCase.Engine.Cascade
