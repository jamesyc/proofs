module
public import BHPT.AtomDecompErase

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition
open Binary Nibble PinMerge

variable {g K v : Nat} {F : Family g}

structure Trim (D : AtomDecomposition F K) where
  cuts : (i : Fin g) → Erasure (D i)

namespace Trim
variable {D : AtomDecomposition F K} (C : D.Trim)

noncomputable def body : AtomDecomposition F K := fun i => (C.cuts i).result

theorem jobs_distinct : C.body.jobs.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun A B ne e => by cases e; exact ne rfl)
      (C.cuts i).jobs_distinct
  · exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

theorem cell_cover {i x} :
    (∃ c : C.body.Cell, C.body.cell c=⟨i,x⟩) ↔ x∉(C.body i).anchors ∧ x∉(C.body i).terminal := by
  refine Iff.trans ?_ ((C.cuts i).free_cover x)
  constructor
  · rintro ⟨⟨a,u⟩,eq⟩
    cases eq
    exact ⟨_,C.body.job_mem a,List.get_mem _ _⟩
  · rintro ⟨A,m,xm⟩
    obtain ⟨a,e⟩ := List.mem_iff_get.mp (C.body.jobs_mem.mpr m)
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp xm
    have hx : ∀ (q : (j : Fin g) × OriginalAtom (F j) K) (z : Fin q.2.free.length),
        C.body.job a=q → ∃ c : C.body.Cell,C.body.cell c=⟨q.1,q.2.free.get z⟩ := by
      intro q z eq
      subst q
      exact ⟨⟨a,z⟩,rfl⟩
    exact hx _ u e

theorem cell_injective {a b : C.body.Cell} (e : C.body.cell a=C.body.cell b) : a=b := by
  have pair : ∀ (p q : (j : Fin g) × OriginalAtom (F j) K)
      (u : Fin p.2.free.length) (w : Fin q.2.free.length),
      p.2∈(C.body p.1).atoms → q.2∈(C.body q.1).atoms →
      (⟨p.1,p.2.free.get u⟩ : (i : Fin g) × Fin (F i).order) =
        ⟨q.1,q.2.free.get w⟩ → p=q := by
    rintro ⟨i,A⟩ ⟨j,B⟩ u w m n eq
    have ij : i=j := congrArg Sigma.fst eq
    subst j
    have ab : A.free.get u=B.free.get w := eq_of_heq (Sigma.mk.inj eq).2
    have same := (C.cuts i).jobs_unique A m B n _ (A.free.get_mem u) (ab.symm ▸ B.free.get_mem w)
    exact congrArg _ same
  obtain ⟨a,u⟩ := a
  obtain ⟨b,w⟩ := b
  have ab := pair (C.body.job a) (C.body.job b) u w (C.body.job_mem a) (C.body.job_mem b) e
  have ej : a=b := Decomp.get_inj (C.jobs_distinct) ab
  subst b
  have eq : (C.body.job a).2.free.get u=(C.body.job a).2.free.get w := eq_of_heq (Sigma.mk.inj e).2
  exact congrArg _ (Decomp.get_inj (C.body.job a).2.freeDistinct eq)

variable (I : D.Installed v)

noncomputable def templates (a : Fin C.body.jobs.length) : AtomTemplate v g :=
  (C.body.job a).2.template (C.body.job a).1 (I.label (C.body.job a).1) (I.slotOK (C.body.job a).1) I.edgeOK

theorem free_pos (a) : 0<(C.templates I a).free := (C.body.job a).2.positive

theorem free_le (a) : (C.templates I a).free≤K := (C.body.job a).2.small

theorem fixed_le (a) : (C.templates I a).fixed≤2 := (C.body.job a).2.boundary

theorem incident (a) : (C.templates I a).freeIncident :=
  (C.body.job a).2.template_free_incident _ _ _ _

theorem reserve_degree (a) (R : AtomRealization (C.templates I a)) (x) :
    count R.edges (fun e => backupTouches e x)≤
      (if x∈R.slots then K+1 else 0)+
        (if x∈(List.finRange (C.templates I a).fixed).map (C.templates I a).anchor then 2 else 0) :=
  tree_backup_degree_credit _ (C.body.job a).2.tree K (C.body.job a).2.small _ _ (C.body.job a).2.ports_small _ _ _ R x

theorem attached (a) : (C.templates I a).attached := by
  exact atom_tree_attached _ (C.body.job a).2.tree _ _ _ (C.body.job a).2.ports_small
    (fun i => ⟨(C.body.job a).2.child i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩) _ _ _

theorem fixed_iff {a x} :
    atomDeficitMask (C.templates I) (.inr x) a=true ↔
      ∃ p∈(C.body.job a).2.fixed,I.label (C.body.job a).1 p=x := by
  change decide (x∈(List.finRange (C.body.job a).2.fixed.length).map
    (fun q => I.label (C.body.job a).1 ((C.body.job a).2.fixed.get q)))=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro m
    obtain ⟨i,_,e⟩ := List.mem_map.mp m
    exact ⟨_,List.get_mem _ i,e⟩
  · rintro ⟨p,m,e⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩

/-- Record the immutable pre-crop component containing a residual job.
Several pieces can refine it, but two that retain the same fixed
original site have to coincide. -/
def refines (a : Fin C.body.jobs.length) (b : Fin D.jobs.length) : Prop :=
  ∃ i, ∃ A B : OriginalAtom (F i) K, C.body.job a=⟨i,A⟩ ∧ D.job b=⟨i,B⟩ ∧
    A.free⊆B.free ∧ A.fixed⊆B.fixed

theorem origin (a) : ∃ b, C.refines a b := by
  obtain ⟨B,m,f,r⟩ := (C.cuts _).refinement (C.body.job_mem a)
  obtain ⟨b,e⟩ := List.mem_iff_get.mp (D.jobs_mem.mpr m)
  exact ⟨b,_,_,_,rfl,e,f,r⟩

theorem source_guest {a b} (r : C.refines a b) : (C.body.job a).1=(D.job b).1 := by
  obtain ⟨i,A,B,u,w,_,_⟩ := r
  rw [u,w]

theorem mask_of {a b} (r : C.refines a b) {x : Fin v}
    (m : atomDeficitMask (C.templates I) (.inr x) a=true) :
    atomDeficitMask I.templates (.inr x) b=true := by
  apply I.fixed_iff.mpr
  have p := (C.fixed_iff I).mp m
  obtain ⟨i,A,B,u,w,_,sub⟩ := r
  rw [u] at p
  rw [w]
  obtain ⟨y,k,e⟩ := p
  exact ⟨y,sub k,e⟩

theorem source_inj {a c b} (ra : C.refines a b) (rc : C.refines c b) {x : Fin v}
    (m : atomDeficitMask (C.templates I) (.inr x) a=true)
    (n : atomDeficitMask (C.templates I) (.inr x) c=true) : a=c := by
  have ha := (C.fixed_iff I).mp m
  have hc := (C.fixed_iff I).mp n
  obtain ⟨i,A,B,u,w,f,s⟩ := ra
  obtain ⟨j,Q,R,y,z,r,t⟩ := rc
  have e := w.symm.trans z
  cases e
  rw [u] at ha
  rw [y] at hc
  obtain ⟨p,hp,ep⟩ := ha
  obtain ⟨q,hq,eq⟩ := hc
  have am := C.body.job_assigned u
  have qm := C.body.job_assigned y
  have k := I.inj i p ((C.cuts i).fixed am hp) q ((C.cuts i).fixed qm hq) (ep.trans eq.symm)
  subst q
  have same := (C.cuts i).refine_unique am qm f r (s hp) hp hq
  subst Q
  exact Decomp.get_inj C.jobs_distinct (u.trans y.symm)

/-- Every real two-column mask count is nonincreasing under cropping.
The proof does not use a probability estimate for a reused label. -/
theorem caps {t} (h : BulkBoundaryCap I.templates t) :
    BulkBoundaryCap (C.templates I) t where
  guest i x := by
    refine Nat.le_trans ?_ (h.guest i x)
    refine Decomp.inject_bound ((List.nodup_finRange _).filter _) _ C.refines ?_ ?_
    · intro a m
      obtain ⟨b,r⟩ := C.origin a
      obtain ⟨l,p⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
      have guest : (C.body.job a).1=i := of_decide_eq_true l
      exact ⟨b,List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((C.source_guest r).symm.trans guest),
          C.mask_of I r p⟩⟩,r⟩
    · intro a m c n b _ u w
      exact C.source_inj I u w (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).2
        (Bool.and_eq_true_iff.mp (List.mem_filter.mp n).2).2
  linked x y ne := by
    refine Nat.le_trans ?_ (h.linked x y ne)
    refine Decomp.inject_bound ((List.nodup_finRange _).filter _) _ C.refines ?_ ?_
    · intro a m
      obtain ⟨b,r⟩ := C.origin a
      obtain ⟨l,p⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
      exact ⟨b,List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨C.mask_of I r l,C.mask_of I r p⟩⟩,r⟩
    · intro a m c n b _ u w
      exact C.source_inj I u w (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
        (Bool.and_eq_true_iff.mp (List.mem_filter.mp n).2).1

theorem cap_of_schedule {t} (cap : D.NonhubCap t)
    (W : List (Site F)) (all : D.allNew W)
    (load : ∀ x y,x≠y→labelMultiplicity (oldNeighbors (W.flatMap I.physical) x) y≤t) :
    BulkBoundaryCap (C.templates I) t :=
  C.caps I (I.cap_of_schedule cap W all load)

end Trim
end BHPT.AtomPrep.AtomDecomposition
