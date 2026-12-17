module
public import BHPT.AtomDecompReembed
public import BHPT.AtomDecompSupply

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Binary Nibble PathCase
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (C : D.Trim)
variable (I : D.Installed v) (P : PaidOrdinaryAtoms (C.templates I))

def Alive (o : Leaf.Occurrence F) : Prop :=
  o∈Leaf.occurrences F ∧ ¬(C.cuts o.1).out o.2.low ∧ ¬(C.cuts o.1).out o.2.high

noncomputable def source (a : Fin C.body.jobs.length) (e : Edge ((C.templates I a).free+(C.templates I a).fixed)) :
    Leaf.Occurrence F := ⟨(C.body.job a).1,Edge.map (C.body.job a).2.embed e⟩

def Covered (o : Leaf.Occurrence F) : Prop :=
  ∃ a,∃ e∈(C.templates I a).graph.edges,C.source I a e=o

theorem covered_of {i} {A : OriginalAtom (F i) K} (m : A∈(C.cuts i).jobs) {f}
    (me : f∈A.graph.edges) : C.Covered I ⟨i,Edge.map A.embed f⟩ := by
  obtain ⟨a,eq⟩ := List.mem_iff_get.mp (C.body.jobs_mem.mpr m)
  have aux : ∀ p : (u : Fin g) × OriginalAtom (F u) K,
      C.body.job a=p → ∀ e∈p.2.graph.edges,C.Covered I ⟨p.1,Edge.map p.2.embed e⟩ := by
    intro p h e em
    subst p
    exact ⟨a,e,em,rfl⟩
  exact aux _ eq _ me

theorem covered {o : Leaf.Occurrence F} (m : C.Alive o) :
    D.Prior o ∨ C.Covered I o := by
  obtain ⟨i,e⟩ := o
  rcases m with ⟨o,ll,hh⟩
  have adj : (F i).graph.Adj e.low e.high :=
    ⟨e,Leaf.occurs_iff.mp o,.inl ⟨rfl,rfl⟩⟩
  by_cases lo : e.low∈(D i).anchors
  · by_cases hi : e.high∈(D i).anchors
    · exact .inl ⟨o,lo,hi⟩
    obtain ⟨A,ma,x⟩ := ((C.cuts i).jobs_cover _).mpr ((C.cuts i).ordinary.mpr ⟨hi,hh⟩)
    have rev := (F i).graph.adj_symm adj
    have y := (C.cuts i).step ma x rev ll
    obtain ⟨j,k,u,w,a⟩ := A.lift_local x y rev
    obtain ⟨f,mf,eq⟩ := A.mapped_edge (e:=e) (A.graph.adj_symm a) w u
    exact .inr (eq ▸ C.covered_of I ma mf)
  · obtain ⟨A,ma,x⟩ := ((C.cuts i).jobs_cover _).mpr ((C.cuts i).ordinary.mpr ⟨lo,ll⟩)
    have y := (C.cuts i).step ma x adj hh
    obtain ⟨j,k,u,w,a⟩ := A.lift_local x y adj
    obtain ⟨f,mf,eq⟩ := A.mapped_edge (e:=e) a u w
    exact .inr (eq ▸ C.covered_of I ma mf)

theorem anchor_name {o : Leaf.Occurrence F} (m : D.Prior o) :
    name (C.image I P) o=name I.label o := by
  unfold name
  rw [C.at_anchor I P m.2.1,C.at_anchor I P m.2.2]

theorem paid_name (a : Fin C.body.jobs.length) (e : Edge ((C.templates I a).free+(C.templates I a).fixed)) :
    name (C.image I P) (C.source I a e)=(Edge.map (P.pick a).embedding e).val := by
  have r : (Edge.map (P.pick a).embedding e).val=
      Orientation.name ((P.pick a).embedding.toFun e.low,(P.pick a).embedding.toFun e.high) :=
    Leaf.name_ofDistinct (fun h => e.low_ne_high ((P.pick a).embedding.injective h))
  rw [r]
  change Orientation.name
    (C.image I P (C.body.job a).1 (Edge.map (C.body.job a).2.embed e).low,
      C.image I P (C.body.job a).1 (Edge.map (C.body.job a).2.embed e).high)=_
  unfold Edge.map Edge.ofDistinct
  split
  · simp only [Edge.low,Edge.high]
    erw [C.at_local I P a e.low,C.at_local I P a e.high]
    rfl
  · simp only [Edge.low,Edge.high]
    erw [C.at_local I P a e.low,C.at_local I P a e.high]
    exact Orientation.name_swap ((P.pick a).embedding.toFun e.low,(P.pick a).embedding.toFun e.high)

theorem guarded {o} (m : D.Prior o) {p} (n : C.Covered I p) :
    name (C.image I P) o≠name (C.image I P) p := by
  obtain ⟨a,e,he,rfl⟩ := n
  intro eq
  rw [C.anchor_name I P m,C.paid_name] at eq
  have h := I.reserved o m _ eq.symm
  have a' : I.edgeOK (Edge.map (P.pick a).embedding e)=true := (P.pick a).edgesAllowed e he
  rw [a'] at h
  contradiction

theorem distinct {o p} (m : C.Alive o) (n : C.Alive p)
    (eq : name (C.image I P) o=name (C.image I P) p) : o=p := by
  rcases C.covered I m with x|x <;> rcases C.covered I n with y|y
  · rw [C.anchor_name I P x,C.anchor_name I P y] at eq
    exact I.exclusive _ x _ y eq
  · exact False.elim (C.guarded I P x y eq)
  · exact False.elim (C.guarded I P y x eq.symm)
  · obtain ⟨a,e,he,rfl⟩ := x
    obtain ⟨b,f,hf,rfl⟩ := y
    rw [C.paid_name,C.paid_name] at eq
    have p : Edge.map (P.pick a).embedding e=Edge.map (P.pick b).embedding f := Subtype.ext eq
    by_cases same : a=b
    · subst b
      exact congrArg (C.source I a) (Leaf.map_edge_inj (P.pick a).embedding p)
    · have h1 : Edge.map (P.pick a).embedding e∈(P.pick a).edges := List.mem_map.mpr ⟨e,he,rfl⟩
      have h2 : Edge.map (P.pick b).embedding f∈(P.pick b).edges := List.mem_map.mpr ⟨f,hf,rfl⟩
      exact False.elim (P.no_shared_edge same h1 (p.symm ▸ h2))

/-- The residual ledger may be any real subgraph disjoint from the
installed anchor edges and the chosen rows; no colors are postulated. -/
structure Untouched (H : Graph v) : Prop where
  prior : ∀ e∈H.edges,∀ o,D.Prior o → e.val≠name I.label o
  ordinary : ∀ e∈H.edges,∀ a,e∉(P.pick a).edges

theorem unused {H : Graph v} (safe : C.Untouched I P H) {o} (h : C.Alive o) :
    name (C.image I P) o ∉ H.edges.map Subtype.val := by
  intro m
  obtain ⟨e,r,eq⟩ := List.mem_map.mp m
  rcases C.covered I h with a|⟨j,f,u,rfl⟩
  · exact safe.prior _ r _ a (eq.trans (C.anchor_name I P a))
  · have same : e=Edge.map (P.pick j).embedding f := Subtype.ext (eq.trans (C.paid_name I P j f))
    exact safe.ordinary e r j (List.mem_map.mpr ⟨f,u,same.symm⟩)

noncomputable def residual : Graph v where
  edges := (Edge.complete v).filter (fun e => decide (e∉I.receipts.map AtomPriorReceipt.paid ∧
    e∉P.choices.flatMap AtomChoice.edges))
  nodup := (Edge.complete_nodup _).filter _

theorem untouched : C.Untouched I P (C.residual I P) where
  prior := by
    intro e m o k eq
    have out := (of_decide_eq_true (List.mem_filter.mp m).2).1
    obtain ⟨r,hr,rfl⟩ := I.prior_paid k
    have w : r.paid=e := Subtype.ext (r.exactPair.trans eq.symm)
    exact out (List.mem_map.mpr ⟨r,hr,w⟩)
  ordinary := by
    intro e m a z
    exact (of_decide_eq_true (List.mem_filter.mp m).2).2
      (List.mem_flatMap.mpr ⟨_,P.pick_mem a,z⟩)

end BHPT.AtomPrep.AtomDecomposition.Trim

namespace BHPT.AtomPrep
open PathCase Binary

theorem exterior_mem {g} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}
    (C : Plans B) (o : Leaf.Occurrence F) :
    o∈exteriorOccurrences C ↔ o∈Leaf.occurrences F ∧
      ¬(C o.1).cutInterior o.2.low ∧ ¬(C o.1).cutInterior o.2.high := by
  obtain ⟨i,e⟩ := o
  change (⟨i,e⟩ : Leaf.Occurrence F)∈(Leaf.occurrences F).filter _ ↔
    _ ∧ ¬(C i).cutInterior e.low ∧ ¬(C i).cutInterior e.high
  rw [List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h.1,((C i).mem_keptGraph e |>.mp
      (List.mem_filter.mpr ⟨Leaf.occurs_iff.mp h.1,decide_eq_true h.2⟩)).2⟩
  · intro h
    exact ⟨h.1,of_decide_eq_true (List.mem_filter.mp
      (((C i).mem_keptGraph e).mpr ⟨Leaf.occurs_iff.mp h.1,h.2⟩)).2⟩

namespace AtomDecomposition.Trim
variable {g n K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {B : (i : Fin g)→BarePacking (F i)} (R : D.Trim)
    (I : D.Installed (hostOrder n)) (P : PaidOrdinaryAtoms (R.templates I)) (C : Plans B)

def Agrees : Prop := ∀ i x,(R.cuts i).out x ↔ (C i).cutInterior x

theorem alive_iff (ok : R.Agrees C) {o} :
    R.Alive o ↔ o∈exteriorOccurrences C := by
  rw [exterior_mem,Alive,ok,ok]

noncomputable def exterior (ok : R.Agrees C) {H} (safe : R.Untouched I P H) :
    Exterior C n where
  image := R.image I P
  injective i _ _ hx hy := R.image_injective I P
    (fun z => hx ((ok i _).mp z)) (fun z => hy ((ok i _).mp z))
  originalEdgesDistinct :=
    Binary.nodup_key_of_injective_on _ _ ((Leaf.occurrences_unique F).filter _)
      (fun a b => R.distinct I P ((R.alive_iff C ok).mpr a) ((R.alive_iff C ok).mpr b))
  residual := H
  unused _ h := R.unused I P safe ((R.alive_iff C ok).mpr h)

end AtomDecomposition.Trim
end BHPT.AtomPrep
