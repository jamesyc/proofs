module
public import BHPT.PathChestCollar

@[expose] public section

/-! A simultaneous reservoir for an entire menu of possible core
cycles, with explicit placement and size bounds. The graph is chosen
before the particular balanced residual subgraph is known. -/

namespace BHPT.PathCase.Engine
variable {b D : Nat} {E : ArcStock b} {δ : Type}

structure Universal (A : ArcStock b) (menu : List δ) (rim : δ → ArcStock b) : Prop where
  activate : ∀ L : List δ, L.Nodup → L ⊆ menu → Trade A (L.flatMap rim)

theorem Universal.park {A : ArcStock b} {menu : List δ} {rim : δ → ArcStock b}
    (U : Universal A menu rim) : Tiled A :=
  (U.activate [] List.nodup_nil (List.nil_subset _)).parked

theorem plant_menu [DecidableEq δ] (valid : Valid E) (rich : Reach E D) (menu : List δ)
    (rim : δ → ArcStock b) (legal : ∀ d ∈ menu, Rim (rim d)) (ban : List (Fin b))
    (room : ban.length + 66*menu.length ≤ D) :
    ∃ A, Planted E ban (33*menu.length) A ∧ Universal A menu rim := by
  induction menu generalizing ban with
  | nil =>
    refine ⟨[],Planted.empty _ _ _,⟨?_⟩⟩
    intro L _ h
    have e : L = [] := by
      cases L with
      | nil => rfl
      | cons a L => exact False.elim (List.not_mem_nil (h (List.mem_cons_self ..)))
    subst L
    exact ⟨Tiled.empty,Tiled.empty⟩
  | cons d menu ih =>
    rw [List.length_cons] at room
    obtain ⟨B,pB,tB⟩ := (legal d (List.mem_cons_self ..)).trade valid rich ban (by omega)
    have fit : (ban++labels B).length + 66*menu.length ≤ D := by
      rw [List.length_append,label_count]
      have hh := pB.cost
      omega
    obtain ⟨A,pA,uA⟩ := ih (fun a h => legal a (List.mem_cons_of_mem _ h)) _ fit
    refine ⟨B++A,(pB.append pA).weak (fun _ h => h)
      (by rw [List.length_cons]; omega),⟨?_⟩⟩
    intro L ln sub
    by_cases picked : d ∈ L
    · have e := List.perm_cons_erase picked
      have n := List.nodup_cons.mp (e.nodup ln)
      have rest : L.erase d ⊆ menu := by
        intro a ha
        have m := sub (e.mem_iff.mpr (List.mem_cons_of_mem _ ha))
        rcases List.mem_cons.mp m with k|k
        · subst a
          exact False.elim (n.1 ha)
        · exact k
      have act := tB.add (uA.activate (L.erase d) n.2 rest)
      apply act.perm
      rw [← List.flatMap_cons]
      exact e.symm.flatMap_right _
    · have rest : L ⊆ menu := by
        intro a ha
        rcases List.mem_cons.mp (sub ha) with e|h
        · exact False.elim (picked (e ▸ ha))
        · exact h
      have q := uA.activate L ln rest
      exact ⟨tB.parked.add q.parked, by rw [List.append_assoc];exact tB.parked.add q.active⟩

end BHPT.PathCase.Engine
