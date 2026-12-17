module
public import BHPT.AtomDecompRegistry
public import BHPT.AtomDecompOwnership

@[expose] public section

/-! The original cropped inventory, before sampling an ordinary atom.
Every surviving edge is listed once, either as an already installed
old edge or under the unique job possessing a non-anchor endpoint. -/
namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Binary Nibble PathCase
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
    (C : D.Trim) (I : D.Installed v)

abbrev oldSite (s : Site F) : Prop := s.2∈(D s.1).anchors

noncomputable def loc (a : Fin C.body.jobs.length) (u : Fin ((C.templates I a).free+(C.templates I a).fixed)) :
    Site F := ⟨(C.body.job a).1,(C.body.job a).2.embed.toFun u⟩

theorem loc_free {a u} (h : u.val<(C.templates I a).free) :
    ∃ t : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,t⟩=C.loc I a u := by
  let t : Fin (C.body.job a).2.free.length := ⟨u.val,h⟩
  have eq : u=Fin.castAdd (C.templates I a).fixed t := Fin.ext rfl
  refine ⟨t,?_⟩
  rw [eq]
  unfold loc
  exact congrArg (Sigma.mk (C.body.job a).1) ((C.body.job a).2.free_at t).symm

theorem loc_present (a : Fin C.body.jobs.length) (u : Fin ((C.templates I a).free+(C.templates I a).fixed)) :
    oldSite (D:=D) (C.loc I a u) ∨ ∃ t : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,t⟩=C.loc I a u := by
  refine Fin.addCases (fun t=>.inr (C.loc_free I t.isLt)) ?_ u
  intro t
  apply Or.inl
  unfold loc oldSite
  change (C.body.job a).2.embed.toFun (Fin.natAdd _ t)∈(D (C.body.job a).1).anchors
  erw [(C.body.job a).2.fixed_at]
  exact (C.cuts _).fixed (C.body.job_mem a) (List.get_mem _ _)

theorem cell_fresh (s : C.body.Cell) : ¬oldSite (D:=D) (C.body.cell s) :=
  ((C.cuts _).live (C.body.job_mem s.1) (List.get_mem _ _)).1

private structure AliveAt (a : Fin C.body.jobs.length) (o : Leaf.Occurrence F) : Prop where
  lo : oldSite (D:=D) (Installed.Head o) ∨ ∃ t : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,t⟩=Installed.Head o
  hi : oldSite (D:=D) (Installed.Tail o) ∨ ∃ t : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,t⟩=Installed.Tail o
  fresh : (∃ t : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,t⟩=Installed.Head o) ∨
    (∃ t : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,t⟩=Installed.Tail o)

private theorem actual_carrier {a e} (h : e∈(C.templates I a).graph.edges) : C.AliveAt a (C.source I a e) := by
  have M := C.loc_present I a e.low
  have N := C.loc_present I a e.high
  have fr := (C.incident I a e h).imp (C.loc_free I) (C.loc_free I)
  unfold source Edge.map Edge.ofDistinct
  split
  · exact ⟨M,N,fr⟩
  · exact ⟨N,M,fr.symm⟩

private theorem actual_unique {a b o} (u : C.AliveAt a o) (t : C.AliveAt b o) : a=b := by
  have aux (s : Site F)
      (x : ∃ i : Fin (C.body.job a).2.free.length,C.body.cell ⟨a,i⟩=s)
      (y : oldSite (D:=D) s ∨ ∃ i : Fin (C.body.job b).2.free.length,C.body.cell ⟨b,i⟩=s) : a=b := by
    obtain ⟨i,eq⟩ := x
    rcases y with h|⟨j,ej⟩
    · exact False.elim (C.cell_fresh ⟨a,i⟩ (eq.symm ▸ h))
    · exact congrArg Sigma.fst (C.cell_injective (eq.trans ej.symm))
  exact u.fresh.elim (fun h=>aux _ h t.lo) (fun h=>aux _ h t.hi)

noncomputable def cropOccurrences : List (Leaf.Occurrence F) :=
  (List.finRange C.body.jobs.length).flatMap fun a=>(C.templates I a).graph.edges.map (C.source I a)

theorem crop_occurrences_once : (C.cropOccurrences I).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a _
    apply List.Pairwise.map (R:=Ne)
    · intro x y ne eq
      exact ne (Leaf.map_edge_inj (C.body.job a).2.embed (eq_of_heq (Sigma.mk.inj eq).2))
    · exact (C.templates I a).graph.nodup
  · apply (List.nodup_finRange _).imp
    intro a b ne x hx y hy eq
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp hy
    exact ne (C.actual_unique (C.actual_carrier I hm) (eq.symm ▸ C.actual_carrier I m))

theorem crop_not_prior {o} (h : o∈C.cropOccurrences I) : ¬D.Prior o := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  intro p
  rcases (C.actual_carrier I he).fresh with ⟨t,e⟩|⟨t,e⟩
  · exact C.cell_fresh ⟨a,t⟩ (e.symm ▸ p.2.1)
  · exact C.cell_fresh ⟨a,t⟩ (e.symm ▸ p.2.2)

theorem prior_crop_list (L : List (Leaf.Occurrence F)) (nd : L.Nodup)
    (al : ∀ o,o∈L↔C.Alive o) : (D.prior++C.cropOccurrences I).Perm L := by
  have u : (D.prior++C.cropOccurrences I).Nodup := List.nodup_append.mpr
    ⟨D.nd_prior,C.crop_occurrences_once I,fun o p _ q e=>
      C.crop_not_prior I q (D.mem_prior.mp (e ▸ p))⟩
  apply (List.perm_ext_iff_of_nodup u nd).mpr
  intro o
  rw [List.mem_append,al]
  exact ⟨fun h=>h.elim (fun z=>C.prior_active (D.mem_prior.mp z)) (fun z=>by
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp z
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp h
    exact C.source_active I hm),fun h=>(C.covered I h).imp D.mem_prior.mpr (fun ⟨a,e,m,eq⟩=>
      List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨e,m,eq⟩⟩)⟩

end BHPT.AtomPrep.AtomDecomposition.Trim
