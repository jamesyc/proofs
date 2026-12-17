module
public import BHPT.AtomDecompTrim
public import BHPT.AtomDecompCollar

@[expose] public section

/-! Open pattern handoff, without pretending erased interiors have
terminal parents. All vertex claims here are on actual surviving
sites, and all picked rows are the original charged template rows. -/

namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Binary Nibble

variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (C : D.Trim)
variable (I : D.Installed v) (P : PaidOrdinaryAtoms (C.templates I))

noncomputable def value (c : C.body.Cell) :=
  (P.pick c.1).embedding.toFun (Fin.castAdd (C.templates I c.1).fixed c.2)

noncomputable def image (i : Fin g) (x : Fin (F i).order) : Fin v := by
  classical
  exact if h : ∃ c : C.body.Cell,C.body.cell c=⟨i,x⟩ then
    C.value I P (Classical.choose h) else I.label i x

variable {i : Fin g} {x y : Fin (F i).order}

theorem at_anchor (m : x∈(D i).anchors) : C.image I P i x=I.label i x := by
  have h : ¬∃ c : C.body.Cell,C.body.cell c=⟨i,x⟩ :=
    fun a => (C.cell_cover.mp a).1 m
  exact dite_eq_right h

theorem at_ordinary {c} (e : C.body.cell c=⟨i,x⟩) :
    C.image I P i x=C.value I P c := by
  have h : ∃ c : C.body.Cell,C.body.cell c=⟨i,x⟩ := ⟨c,e⟩
  have eq := C.cell_injective ((Classical.choose_spec h).trans e.symm)
  unfold image
  rw [dite_eq_left h,eq]

theorem slot_mem (c : C.body.Cell) :
    ((C.body.cell c).1,C.value I P c)∈AtomChoice.slots (Sigma.mk c.1 (P.pick c.1)) :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c.2,List.mem_finRange _,rfl⟩,rfl⟩

theorem slot_permitted (c : C.body.Cell) :
    I.slotOK (C.body.cell c).1 (C.value I P c)=true :=
  (P.pick c.1).slotsAllowed c.2

theorem no_collision (a b : C.body.Cell) (same : (C.body.cell a).1=(C.body.cell b).1)
    (e : C.value I P a=C.value I P b) : a=b := by
  obtain ⟨r,u⟩ := a
  obtain ⟨s,w⟩ := b
  by_cases eq : r=s
  · subst s
    have id : u=w := Fin.ext
      (congrArg (fun t : Fin ((C.templates I r).free+(C.templates I r).fixed) => t.val)
        ((P.pick r).embedding.injective e))
    subst w
    rfl
  · have q := C.slot_mem I P ⟨s,w⟩
    rw [←same,←e] at q
    exact False.elim (P.no_shared_slot eq (C.slot_mem I P ⟨r,u⟩) q)

theorem cell_exists (hx : ¬(C.cuts i).out x) (a : x∉(D i).anchors) :
    ∃ c,C.body.cell c=⟨i,x⟩ :=
  C.cell_cover.mpr ⟨a,fun h => hx (Decomp.mem_vertices.mp h)⟩

theorem ordinary_permitted (hx : ¬(C.cuts i).out x) (a : x∉(D i).anchors) :
    I.slotOK i (C.image I P i x)=true := by
  obtain ⟨c,m⟩ := C.cell_exists hx a
  have q := C.slot_permitted I P c
  rw [m] at q
  rw [C.at_ordinary I P m]
  exact q

theorem image_injective (hx : ¬(C.cuts i).out x) (hy : ¬(C.cuts i).out y)
    (e : C.image I P i x=C.image I P i y) : x=y := by
  by_cases a : x∈(D i).anchors
  · rw [C.at_anchor I P a] at e
    by_cases b : y∈(D i).anchors
    · rw [C.at_anchor I P b] at e
      exact I.inj i _ a _ b e
    · have op := C.ordinary_permitted I P hy b
      rw [←e,I.booked i x a] at op
      contradiction
  · by_cases b : y∈(D i).anchors
    · have op := C.ordinary_permitted I P hx a
      rw [e,C.at_anchor I P b,I.booked i y b] at op
      contradiction
    obtain ⟨c,r⟩ := C.cell_exists hx a
    obtain ⟨d,s⟩ := C.cell_exists hy b
    rw [C.at_ordinary I P r,C.at_ordinary I P s] at e
    have k := C.no_collision I P c d (by rw [r,s]) e
    subst d
    exact eq_of_heq (Sigma.mk.inj (r.symm.trans s)).2

/-- The physical embedding on every local index, including both
attachments if present. -/
theorem at_local (a : Fin C.body.jobs.length)
    (t : Fin ((C.templates I a).free+(C.templates I a).fixed)) :
    C.image I P (C.body.job a).1 ((C.body.job a).2.embed.toFun t) =
      (P.pick a).embedding.toFun t := by
  refine Fin.addCases ?_ ?_ t
  · intro u
    erw [(C.body.job a).2.free_at]
    exact C.at_ordinary I P (c:=⟨a,u⟩) rfl
  · intro u
    erw [(C.body.job a).2.fixed_at]
    rw [C.at_anchor I P ((C.cuts _).fixed (C.body.job_mem a)
      ((C.body.job a).2.fixed.get_mem u))]
    exact ((P.pick a).attends u).symm

/-- The original active site of a requested endpoint identifies a
unique actual (job,local free slot), independently of payment. -/
theorem endpoint_cell {A} (hm : (C.cuts i).EndSite x A) :
    ∃ a : Fin C.body.jobs.length, C.body.job a=⟨i,A⟩ ∧
      ∃ u,C.body.cell ⟨a,u⟩=⟨i,x⟩ := by
  obtain ⟨a,e⟩ := List.mem_iff_get.mp (C.body.jobs_mem.mpr hm.1)
  obtain ⟨u,xu⟩ := List.mem_iff_get.mp hm.2.1
  have slot : ∀ b : (j : Fin g) × OriginalAtom (F j) K, C.body.job a=b →
      ∀ t : Fin b.2.free.length, ∃ w,C.body.cell ⟨a,w⟩=⟨b.1,b.2.free.get t⟩ := by
    intro b eq t
    subst b
    exact ⟨t,rfl⟩
  exact ⟨a,e,xu ▸ slot _ e u⟩

end BHPT.AtomPrep.AtomDecomposition.Trim
