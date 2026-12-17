module
public import BHPT.PathChestBeforeBindings

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

/-- Either of the two new names or any newly paid interior
site in one of its two true four-edge arms. -/
def doubleSites (D : DBook A L G j q) (P : PaidOrdinaryAtoms D.roster.templates)
    (i : Fin j) (z : Fin q) (x : Fin (hostOrder b)) :=
  ∃ s, D.new i z s = x ∨ (D.route P i z s).interior x

theorem double_before {i z x} (h : doubleSites D P i z x) : D.before i x = true := by
  obtain ⟨s,rfl|h⟩ := h
  · exact D.new_open i z s
  · exact (D.free_before (D.actual_fresh P i z s h)).1

theorem double_later {i z x} (h : doubleSites D P i z x) : D.afterFree P i x = false := by
  obtain ⟨s,rfl|h⟩ := h
  · cases s
    · rw [← D.left_finish P i z];exact D.site_forbidden P i z false _
    · rw [← D.right_start P i z];exact D.site_forbidden P i z true _
  · obtain ⟨u,_,_,rfl⟩ := h
    exact D.site_forbidden P i z s u

theorem double_unique {i z y x} (h : doubleSites D P i z x)
    (f : doubleSites D P i y x) : z=y := by
  obtain ⟨s,p⟩ := h
  obtain ⟨l,q⟩ := f
  rcases p with p|p <;> rcases q with q|q
  · have e := DPair.Projection.site_unique L (p.trans q.symm)
    exact D.idx_inj i e.2
  · exact False.elim ((D.free_before (D.actual_fresh P i y l q)).2.1
      (p ▸ D.new_blocked i z s))
  · exact False.elim ((D.free_before (D.actual_fresh P i z s p)).2.1
      (q ▸ D.new_blocked i y l))
  · by_cases t : ((i,z),s)=((i,y),l)
    · exact congrArg (fun a => a.1.2) t
    · exact False.elim (D.interior_disjoint P i z y s l t p q)

theorem double_left {i z x}
    (h : ∃ a : Fin 5, 0 < a.val ∧ (D.route P i z false).site a = x) :
    doubleSites D P i z x := by
  obtain ⟨a,p,rfl⟩ := h
  refine ⟨false,?_⟩
  by_cases e : a.val = 4
  · rw [show a=Fin.last 4 from Fin.ext e]
    exact .inl (D.left_finish P i z).symm
  · exact .inr ⟨a,p,by have q := a.isLt;omega,rfl⟩

theorem double_right {i z x}
    (h : ∃ a : Fin 5, a.val < 4 ∧ (D.route P i z true).site a = x) :
    doubleSites D P i z x := by
  obtain ⟨a,p,rfl⟩ := h
  refine ⟨true,?_⟩
  by_cases e : a.val = 0
  · rw [show a=0 from Fin.ext e]
    exact .inl (D.right_start P i z).symm
  · exact .inr ⟨a,by omega,p,rfl⟩

end BHPT.PathCase.StageG
