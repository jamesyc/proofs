module
public import BHPT.AtomDecompBudget
public import BHPT.SmallCorePrescribedSizes
public import BHPT.SmallCoreKempeSurplus
public import BHPT.SmallCoreAnchorMass

@[expose] public section

/-! Kempe components on original multigraph copy IDs, not merged
endpoint pairs. Their conflict graph is simple even for parallel
copies, and every vertex has at most one opposite copy per endpoint. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed
open Coloring

variable {l r p k : Nat}

/-- Equitable balancing is separate from list-constrained prescribed
coloring: here all colors are available. -/
structure Plain (G : BipartiteCopies l r p) (k : Nat) where
  color : Fin p→Fin k
  leftOnce : ∀ a b,G.left a=G.left b→color a=color b→a=b
  rightOnce : ∀ a b,G.right a=G.right b→color a=color b→a=b

namespace Plain
variable {G : BipartiteCopies l r p} (C : Plain G k)

def clash (e f : Fin p) : Prop := G.left e=G.left f ∨ G.right e=G.right f

theorem clash_symm {e f : Fin p} (h : clash (G:=G) e f) : clash (G:=G) f e :=
  h.elim (fun a => .inl a.symm) (fun a => .inr a.symm)

def alternate (a b : Fin k) (e f : Fin p) : Prop :=
  ((C.color e=a ∧ C.color f=b) ∨ (C.color e=b ∧ C.color f=a)) ∧ clash (G:=G) e f

theorem alternate_symm {a b : Fin k} {e f : Fin p} (h : C.alternate a b e f) :
    C.alternate a b f e :=
  ⟨h.1.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩),clash_symm h.2⟩

noncomputable def copyConflict (a b : Fin k) : Graph p := by
  classical
  exact ⟨(Edge.complete p).filter (fun e => decide (C.alternate a b e.low e.high)),
    (Edge.complete_nodup p).filter _⟩

theorem conflict_adj {a b : Fin k} (ne : a≠b) {e f : Fin p} :
    (C.copyConflict a b).Adj e f ↔ C.alternate a b e f := by
  classical
  constructor
  · rintro ⟨g,gm,h | h⟩
    · exact h.1.symm ▸ h.2.symm ▸ of_decide_eq_true (List.mem_filter.mp gm).2
    · exact h.1.symm ▸ h.2.symm ▸ C.alternate_symm (of_decide_eq_true (List.mem_filter.mp gm).2)
  · intro h
    have ef : e≠f := by
      intro eq
      subst f
      rcases h.1 with h | h
      · exact ne (h.1.symm.trans h.2)
      · exact ne (h.2.symm.trans h.1)
    obtain ⟨g,gm,t | t⟩ := Graph.adj_complete.mpr ef
    · exact ⟨g,List.mem_filter.mpr ⟨gm,decide_eq_true (t.1 ▸ t.2 ▸ h)⟩,.inl t⟩
    · exact ⟨g,List.mem_filter.mpr ⟨gm,decide_eq_true (t.1 ▸ t.2 ▸ C.alternate_symm h)⟩,.inr t⟩

theorem conflict_degree {a b : Fin k} (ne : a≠b) (e : Fin p) :
    (C.copyConflict a b).degree e≤2 := by
  classical
  let z := if C.color e=a then b else a
  let x := if h : ∃ f,C.color f=z ∧ G.left f=G.left e then Classical.choose h else e
  let y := if h : ∃ f,C.color f=z ∧ G.right f=G.right e then Classical.choose h else e
  refine AtomPrep.Decomp.degree_le_cover _ e [x,y] ?_
  intro f hf
  obtain ⟨colors,touch⟩ := (C.conflict_adj ne).mp hf
  have col : C.color f=z := by
    rcases colors with c | c
    · simp [z,c.1,c.2]
    · have n : C.color e≠a := c.1 ▸ ne.symm
      simp [z,n,c.2]
  rcases touch with h | h
  · let hh : ∃ g,C.color g=z ∧ G.left g=G.left e := ⟨f,col,h.symm⟩
    have fEq : f=x := by
      dsimp only [x]
      rw [dite_eq_left hh]
      exact C.leftOnce _ _ (h.symm.trans (Classical.choose_spec hh).2.symm)
        (col.trans (Classical.choose_spec hh).1.symm)
    exact List.mem_cons.mpr (.inl fEq)
  · let hh : ∃ g,C.color g=z ∧ G.right g=G.right e := ⟨f,col,h.symm⟩
    have fEq : f=y := by
      dsimp only [y]
      rw [dite_eq_left hh]
      exact C.rightOnce _ _ (h.symm.trans (Classical.choose_spec hh).2.symm)
        (col.trans (Classical.choose_spec hh).1.symm)
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr fEq))

def copyCount (C : Plain G k) (a : Fin k) : Nat := (bucket (List.finRange p) C.color a).length

private theorem one_side_count {H : Graph p} {A : List (Fin p)} (nd : A.Nodup)
    (one : ∀ e∈H.edges,(e.low∈A ∧ e.high∉A) ∨ (e.high∈A ∧ e.low∉A)) :
    mass A H.degree=H.edges.length := by
  classical
  have eq : mass A H.degree =
      mass H.edges (fun e => (A.filter (fun x => Graph.incident x e)).length) :=
    mass_filter_count A H.edges Graph.incident
  rw [eq]
  have unit (e : Edge p) (em : e∈H.edges) :
      (A.filter (fun x => Graph.incident x e)).length=1 := by
    let S := A.filter (fun x => Graph.incident x e)
    suffices aux : ∃ y,S.Perm [y] by
      obtain ⟨y,h⟩ := aux
      exact h.length_eq
    have ns := nd.filter (fun x => Graph.incident x e)
    rcases one e em with h | h
    · refine ⟨e.low,(List.perm_ext_iff_of_nodup ns (by simp)).mpr ?_⟩
      intro y
      simp only [List.mem_filter,List.mem_singleton]
      constructor
      · rintro ⟨ya,hh⟩
        rcases (show y=e.low ∨ y=e.high from of_decide_eq_true hh) with yy|yy
        · exact yy
        · exact False.elim (h.2 (yy ▸ ya))
      · intro yy
        subst y
        exact ⟨h.1,decide_eq_true (.inl rfl)⟩
    · refine ⟨e.high,(List.perm_ext_iff_of_nodup ns (by simp)).mpr ?_⟩
      intro y
      simp only [List.mem_filter,List.mem_singleton]
      constructor
      · rintro ⟨ya,hh⟩
        rcases (show y=e.low ∨ y=e.high from of_decide_eq_true hh) with yy|yy
        · exact False.elim (h.2 (yy ▸ ya))
        · exact yy
      · intro yy
        subst y
        exact ⟨h.1,decide_eq_true (.inr rfl)⟩
  unfold mass
  rw [List.map_congr_left unit]
  have e := mass_const H.edges 1
  simpa only [mass,Nat.one_mul] using e

theorem component_alternate {a b : Fin k} (ne : a≠b) {e x : Fin p}
    (xe : x∈component (C.copyConflict a b) e)
    (ec : C.color e=a ∨ C.color e=b) : C.color x=a ∨ C.color x=b := by
  obtain route := mem_component.mp xe
  clear xe
  induction route with
  | same _ => exact ec
  | @next z w t step later ih =>
    have use := (C.conflict_adj ne).mp step
    exact ih (use.1.elim (fun h => .inr h.2) (fun h => .inl h.2))

theorem component_one_side {a b : Fin k} (ne : a≠b) (e : Fin p)
    (ec : C.color e=a ∨ C.color e=b) :
    let X := component (C.copyConflict a b) e
    let A := bucket X C.color a
    let B := bucket X C.color b
    A.length≤B.length+1 ∧ B.length≤A.length+1 := by
  let H := C.copyConflict a b
  let X := component H e
  let J := H.induce X
  let A := bucket X C.color a
  let B := bucket X C.color b
  have cross (u : Edge p) (um : u∈J.edges) :
      (C.color u.low=a ∧ C.color u.high=b) ∨ (C.color u.low=b ∧ C.color u.high=a) := by
    exact ((C.conflict_adj ne).mp ⟨u,((H.mem_induce _ u).mp um).1,.inl ⟨rfl,rfl⟩⟩).1
  have nd := component_nd H e
  have sides {v : Fin p} {j : Fin k} : v∈bucket X C.color j ↔ v∈X ∧ C.color v=j := by
    simp [bucket]
  have hits (M : List (Fin p)) (mn : M.Nodup)
      (each : ∀ u∈J.edges,(u.low∈M ∧ u.high∉M) ∨ (u.high∈M ∧ u.low∉M)) :
      J.edges.length≤2*M.length := by
    have h := DegreeLedger.sum_map_le M J.degree (fun _ => 2) (fun v _ =>
      Nat.le_trans (Graph.degree_induce_le H X _) (C.conflict_degree ne v))
    change mass M J.degree≤mass M (fun _ => 2) at h
    rwa [one_side_count mn each,mass_const] at h
  have aCap : J.edges.length≤2*A.length := by
    apply hits A (nd.filter _)
    intro u um
    have loc := ((H.mem_induce _ u).mp um).2
    rcases cross u um with h | h
    · exact .inl ⟨sides.mpr ⟨loc.1,h.1⟩,fun u => ne ((sides.mp u).2.symm.trans h.2)⟩
    · exact .inr ⟨sides.mpr ⟨loc.2,h.2⟩,fun u => ne ((sides.mp u).2.symm.trans h.1)⟩
  have bCap : J.edges.length≤2*B.length := by
    apply hits B (nd.filter _)
    intro u um
    have loc := ((H.mem_induce _ u).mp um).2
    rcases cross u um with h | h
    · exact .inr ⟨sides.mpr ⟨loc.2,h.2⟩,fun u => ne (h.1.symm.trans (sides.mp u).2)⟩
    · exact .inl ⟨sides.mpr ⟨loc.1,h.1⟩,fun u => ne (h.2.symm.trans (sides.mp u).2)⟩
  have join := component_edge_lower H e
  change X.length≤J.edges.length+1 at join
  have partition : (A++B).Perm X := (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨nd.filter _,nd.filter _,by
        intro x hm y ym eq
        exact ne ((sides.mp hm).2.symm.trans (eq.symm ▸ (sides.mp ym).2))⟩) nd).mpr (by
    intro x
    rw [List.mem_append]
    constructor
    · exact fun m => m.elim (fun h => (sides.mp h).1) (fun h => (sides.mp h).1)
    · intro xm
      rcases C.component_alternate ne xm ec with m | m
      · exact .inl (sides.mpr ⟨xm,m⟩)
      · exact .inr (sides.mpr ⟨xm,m⟩))
  have exactCount := partition.length_eq
  rw [List.length_append] at exactCount
  change A.length≤B.length+1 ∧ B.length≤A.length+1
  omega

end Plain
end BHPT.SmallCore.BipartiteCopies.Prescribed
