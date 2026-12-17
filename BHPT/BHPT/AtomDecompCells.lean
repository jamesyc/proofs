module
public import BHPT.AtomDecompTemplate
public import BHPT.AtomEdgeRejoin

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition
open Binary Nibble

variable {g K v : Nat} {F : Family g} (D : AtomDecomposition F K)

abbrev job (a : Fin D.jobs.length) := D.jobs.get a

theorem jobs_mem {i} {A : OriginalAtom (F i) K} :
    (⟨i,A⟩ : (u : Fin g) × OriginalAtom (F u) K) ∈ D.jobs ↔ A∈(D i).atoms := by
  constructor
  · intro h
    obtain ⟨j,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨B,b,eq⟩ := List.mem_map.mp m
    cases eq
    exact b
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨A,h,rfl⟩⟩

theorem job_mem (a : Fin D.jobs.length) : (D.job a).2∈(D (D.job a).1).atoms :=
  (D.jobs_mem).mp (List.get_mem _ _)

theorem jobs_distinct (h : D.Sound) : D.jobs.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun A B ne e => by cases e; exact ne rfl)
      (h i).atomsDistinct
  · exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

abbrev Cell := (a : Fin D.jobs.length) × Fin (D.job a).2.free.length

def cell (c : D.Cell) : (i : Fin g) × Fin (F i).order :=
  ⟨(D.job c.1).1,(D.job c.1).2.free.get c.2⟩

theorem cell_cover (h : D.Sound) {i x} :
    (∃ c : D.Cell, D.cell c=⟨i,x⟩) ↔ x∉(D i).anchors ∧ x∉(D i).terminal := by
  rw [← (h i).freeCover]
  constructor
  · rintro ⟨⟨a,u⟩,eq⟩
    cases eq
    exact ⟨_,D.job_mem a,List.get_mem _ _⟩
  · rintro ⟨A,m,xm⟩
    obtain ⟨a,e⟩ := List.mem_iff_get.mp (D.jobs_mem.mpr m)
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp xm
    have hx : ∀ (q : (j : Fin g) × OriginalAtom (F j) K) (z : Fin q.2.free.length),
        D.job a=q → ∃ c : D.Cell,D.cell c=⟨q.1,q.2.free.get z⟩ := by
      intro q z eq
      subst q
      exact ⟨⟨a,z⟩,rfl⟩
    exact hx _ u e

theorem cell_injective (h : D.Sound) {a b : D.Cell} (e : D.cell a=D.cell b) : a=b := by
  have pair : ∀ (p q : (j : Fin g) × OriginalAtom (F j) K)
      (u : Fin p.2.free.length) (w : Fin q.2.free.length),
      p.2∈(D p.1).atoms → q.2∈(D q.1).atoms →
      (⟨p.1,p.2.free.get u⟩ : (i : Fin g) × Fin (F i).order) =
        ⟨q.1,q.2.free.get w⟩ → p=q := by
    rintro ⟨i,A⟩ ⟨j,B⟩ u w m n eq
    have ij : i=j := congrArg Sigma.fst eq
    subst j
    have ab : A.free.get u=B.free.get w := eq_of_heq (Sigma.mk.inj eq).2
    have same := (h i).freeUnique A m B n _ (A.free.get_mem u) (ab.symm ▸ B.free.get_mem w)
    exact congrArg _ same
  obtain ⟨a,u⟩ := a
  obtain ⟨b,w⟩ := b
  have ab := pair (D.job a) (D.job b) u w (D.job_mem a) (D.job_mem b) e
  have ej : a=b := Decomp.get_inj (D.jobs_distinct h) ab
  subst b
  have eq : (D.job a).2.free.get u=(D.job a).2.free.get w := eq_of_heq (Sigma.mk.inj e).2
  exact congrArg _ (Decomp.get_inj (D.job a).2.freeDistinct eq)

def Prior (o : Leaf.Occurrence F) : Prop :=
  o∈Leaf.occurrences F ∧ o.2.low∈(D o.1).anchors ∧ o.2.high∈(D o.1).anchors

def name (L : (i : Fin g)→Fin (F i).order→Fin v) (o : Leaf.Occurrence F) :=
  Orientation.name (L o.1 o.2.low,L o.1 o.2.high)

/-- The exposure supplies labels only on real anchors. `label` off
those sites is used as a filler; no condition is made on its values. -/
structure Installed (D : AtomDecomposition F K) (v : Nat) where
  valid : D.Sound
  label : (i : Fin g)→Fin (F i).order→Fin v
  slotOK : Fin g→Fin v→Bool
  edgeOK : Edge v→Bool
  inj : ∀ i,∀ x∈(D i).anchors,∀ y∈(D i).anchors,label i x=label i y→x=y
  booked : ∀ i,∀ x∈(D i).anchors,slotOK i (label i x)=false
  exclusive : ∀ o,D.Prior o→∀ p,D.Prior p→name label o=name label p→o=p
  reserved : ∀ o,D.Prior o→∀ e : Edge v, e.val=name label o→edgeOK e=false

namespace Installed
variable {D} (I : D.Installed v)

noncomputable def templates (a : Fin D.jobs.length) : AtomTemplate v g :=
  (D.job a).2.template (D.job a).1 (I.label (D.job a).1) (I.slotOK (D.job a).1) I.edgeOK

theorem free_pos (a) : 0<(I.templates a).free := (D.job a).2.positive

theorem free_le (a) : (I.templates a).free≤K := (D.job a).2.small

theorem fixed_le (a) : (I.templates a).fixed≤2 := (D.job a).2.boundary

theorem incident (a) : (I.templates a).freeIncident :=
  (D.job a).2.template_free_incident _ _ _ _

theorem reserve_degree (a) (R : AtomRealization (I.templates a)) (x) :
    count R.edges (fun e => backupTouches e x)≤
      (if x∈R.slots then K+1 else 0)+
        (if x∈(List.finRange (I.templates a).fixed).map (I.templates a).anchor then 2 else 0) :=
  tree_backup_degree_credit _ (D.job a).2.tree K (D.job a).2.small _ _ (D.job a).2.ports_small _ _ _ R x

end Installed
end BHPT.AtomPrep.AtomDecomposition
