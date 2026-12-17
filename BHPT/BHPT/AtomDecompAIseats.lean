module
public import BHPT.AtomDecompAIwriters

@[expose] public section

/-! Count the actual ordinary sites in the surviving jobs of each
guest. No phantom site is charged to the final color budget. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Decomp Binary Nibble
variable {g K : Nat} {F : Family g} (D : AtomDecomposition F K)

noncomputable def seats (i : Fin g) := (D.atGuest i).flatMap (D.chamber i)

theorem seats_inside (h : D.Sound) {i} {x : Fin (F i).order} :
    x∈D.seats i ↔ x∉(D i).anchors ∧ x∉(D i).terminal := by
  rw [←(h i).freeCover]
  constructor
  · intro a
    obtain ⟨b,m,y⟩ := List.mem_flatMap.mp a
    obtain ⟨A,e⟩ := D.within ((mem_vertices (P:=D.here i)).mp m)
    rw [D.chamber_eq e] at y
    exact ⟨A,D.job_assigned e,y⟩
  rintro ⟨A,a,y⟩
  obtain ⟨b,e⟩ := List.mem_iff_get.mp (D.jobs_mem.mpr a)
  change D.job b=⟨i,A⟩ at e
  exact List.mem_flatMap.mpr ⟨b,(mem_vertices (P:=D.here i)).mpr
    (congrArg Sigma.fst e),by rwa [D.chamber_eq e]⟩

theorem seats_distinct (h : D.Sound) (i) : (D.seats i).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro b m
    obtain ⟨A,e⟩ := D.within ((mem_vertices (P:=D.here i)).mp m)
    rw [D.chamber_eq e]
    exact A.freeDistinct
  have choose (a : Fin D.jobs.length) (x : Fin (F i).order) (m : x∈D.chamber i a) :
      ∃ A,D.job a=⟨i,A⟩ ∧ x∈A.free := by
    by_cases r : D.here i a
    · obtain ⟨A,e⟩ := D.within r
      rw [D.chamber_eq e] at m
      exact ⟨A,e,m⟩
    unfold here at r
    rw [chamber,dite_eq_right r] at m
    cases m
  apply (nd (D.here i)).imp
  intro a b ne x hx y hy same
  subst y
  obtain ⟨A,e,z⟩ := choose _ _ hx
  obtain ⟨B,f,w⟩ := choose _ _ hy
  have eq := (h i).freeUnique A (D.job_assigned e) B (D.job_assigned f) _ z w
  subst B
  exact ne (get_inj (D.jobs_distinct h) (e.trans f.symm))

theorem seats_all (h : D.Sound) (i) :
    ((D i).anchors++D.seats i++(D i).terminal).Perm (List.finRange (F i).order) := by
  have q : ((D i).anchors++D.seats i).Nodup := List.nodup_append.mpr
    ⟨(h i).anchorsDistinct,D.seats_distinct h i,fun _ a _ b e =>
      ((D.seats_inside h).mp b).1 (e ▸ a)⟩
  have r : ((D i).anchors++D.seats i++(D i).terminal).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨q,(h i).terminalsDistinct,?_⟩
    intro x hx y hy e
    subst y
    exact (List.mem_append.mp hx).elim ((h i).terminalFree x hy)
      (fun b => ((D.seats_inside h).mp b).2 hy)
  apply (List.perm_ext_iff_of_nodup r (List.nodup_finRange _)).mpr
  intro x
  simp only [List.mem_append,D.seats_inside h,List.mem_finRange,iff_true]
  by_cases a : x∈(D i).anchors
  · exact .inl (.inl a)
  by_cases t : x∈(D i).terminal
  · exact .inr t
  exact .inl (.inr ⟨a,t⟩)

end BHPT.AtomPrep.AtomDecomposition
