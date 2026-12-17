module
public import BHPT.AtomDecompCells

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Installed

variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable (I : D.Installed v)

noncomputable def phase (i : Fin g) (x : Fin (F i).order) : AtomVertexPhase I.templates := by
  classical
  exact if x∈(D i).terminal then .terminal else
    if h : ∃ c : D.Cell,D.cell c=⟨i,x⟩ then
      .ordinary (Classical.choose h).1 (Classical.choose h).2
    else .old

variable {i : Fin g} {x : Fin (F i).order}

theorem terminal : I.phase i x=.terminal ↔ x∈(D i).terminal := by
  classical
  unfold phase
  split
  · exact iff_of_true rfl ‹_›
  · split <;> exact iff_of_false (by intro e; cases e) ‹_›

theorem old : I.phase i x=.old ↔ x∈(D i).anchors := by
  classical
  unfold phase
  split
  · exact iff_of_false (by intro e; cases e) ((I.valid i).terminalFree _ ‹_›)
  · split
    · rename_i h
      exact iff_of_false (by intro e; cases e) ((D.cell_cover I.valid).mp h).1
    · rename_i ot h
      exact iff_of_true rfl (Classical.byContradiction fun a =>
        h ((D.cell_cover I.valid).mpr ⟨a,ot⟩))

theorem ordinary {a} {u} :
    I.phase i x=.ordinary a u ↔ D.cell ⟨a,u⟩=⟨i,x⟩ := by
  classical
  constructor
  · unfold phase
    split
    · intro h; contradiction
    · split
      · rename_i h
        let c := Classical.choose h
        have good : D.cell c=⟨i,x⟩ := Classical.choose_spec h
        change AtomVertexPhase.ordinary (S:=I.templates) c.1 c.2 = _ → _
        intro e
        cases e
        exact good
      · intro h; contradiction
  · intro e
    have s : ∃ c : D.Cell,D.cell c=⟨i,x⟩ := ⟨⟨a,u⟩,e⟩
    have out := ((D.cell_cover I.valid).mp s).2
    have eq := D.cell_injective I.valid ((Classical.choose_spec s).trans e.symm)
    unfold phase
    rw [ite_eq_right out,dite_eq_left s]
    exact congrArg (fun c : D.Cell => AtomVertexPhase.ordinary (S:=I.templates) c.1 c.2) eq

theorem active_iff : (I.phase i x).active=true ↔ x∉(D i).terminal := by
  rw [← I.terminal,← AtomVertexPhase.inactive]
  simp

noncomputable def layout : OrdinaryVertexLayout F I.templates where
  phase := I.phase
  before := I.label
  oldInjective i x y a b := I.inj i x (I.old.mp a) y (I.old.mp b)
  ordinaryGuest _ _ _ _ h := congrArg Sigma.fst (I.ordinary.mp h)
  ordinaryLabelsUnique _ _ _ _ _ h k :=
    eq_of_heq (Sigma.mk.inj ((I.ordinary.mp h).symm.trans (I.ordinary.mp k))).2
  oldProtected := by
    intro i x a z m eq hz e
    subst z
    change I.slotOK (I.templates a).guest (I.label i x)=true at hz
    rw [eq,I.booked i x (I.old.mp m)] at hz
    contradiction
  parent i := (D i).parent
  parentKeeps i x h := I.active_iff.mpr ((I.valid i).parentActive x (I.terminal.mp h))
  parentUnique i x y a b := (I.valid i).parentUnique _ (I.terminal.mp a) _ (I.terminal.mp b)

theorem at_free (a : Fin D.jobs.length) (u : Fin (D.job a).2.free.length) :
    I.layout.phase (D.job a).1 ((D.job a).2.free.get u)=.ordinary a u :=
  I.ordinary.mpr rfl

theorem at_fixed (a : Fin D.jobs.length) (u : Fin (D.job a).2.fixed.length) :
    I.layout.phase (D.job a).1 ((D.job a).2.fixed.get u)=.old :=
  I.old.mpr ((I.valid _).boundaryRole _ (D.job_mem a) _ (List.get_mem _ u))

end BHPT.AtomPrep.AtomDecomposition.Installed
