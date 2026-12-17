module
public import BHPT.AtomDecompLchoice
public import BHPT.AtomDecompIadjacency

@[expose] public section

/-! Reverse reveal indexing for every original and recropped job.
The host ledger is a separate parameter: all choices of orientation
are made on the immutable source names. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Nibble PathCase Decomp
variable {g v K : Nat} {F : Family g} (D : AtomDecomposition F K)

structure Expansion (D : AtomDecomposition F K) where
  origin : ∀ a, (D.job a).2.Origin
  primaryFirst : ∀ a,∀ h : (origin a).primary<(D.job a).2.fixed.length,
    (D.job a).2.First (D (D.job a).1) ⟨(origin a).primary,h⟩

def markable (m : D.Cell→Bool) : Prop :=
  (∀ a p,m ⟨a,(D.job a).2.child p⟩=false) ∧ ∀ a,∃ t,m ⟨a,t⟩=false

def secured : Prop := ∀ a,(D.job a).2.Saved (D (D.job a).1)

def Expansion.clean {D : AtomDecomposition F K} (R : D.Expansion) (m : D.Cell→Bool) : Prop :=
  ∀ a,m ⟨a,(D.job a).2.number (R.origin a).name⟩=false

theorem uncut_secured : D.secured :=
  fun a => (D.job a).2.saved_of_subset _ (D.job_mem a) (fun _ m => m)

/-- Dependency on validity is local to the chronology, not to
full-tree free coverage, which is false after a path crop. -/
def fronts : Prop := ∀ a,0<(D.job a).2.fixed.length →
  ∃ i,(D.job a).2.First (D (D.job a).1) i

theorem correct_fronts (v : D.Sound) : D.fronts :=
  fun a => (D.job a).2.first_contact _ (v _) (D.uncut_secured a)

theorem can_expand (h : D.fronts) {m} (mark : D.markable m) :
    ∃ R : D.Expansion, R.clean m := by
  have one (a) : Nonempty ((D.job a).2.Start (D (D.job a).1) (fun t => m ⟨a,t⟩)) := by
    let A := (D.job a).2
    by_cases z : 0<A.fixed.length
    · obtain ⟨i,b⟩ := h a z
      exact ⟨⟨⟨_,A.free.get_mem (A.child i),i.val,fun _ => i.isLt,fun _ => rfl⟩,
        by rw [A.number_get]; exact mark.1 _ _,fun _ => b⟩⟩
    · obtain ⟨i,b⟩ := mark.2 a
      exact ⟨⟨⟨_,A.free.get_mem i,0,fun q => False.elim (z q),fun q => False.elim (z q)⟩,
        by rw [A.number_get]; exact b,fun q => False.elim (z q)⟩⟩
  exact ⟨⟨fun a => (Classical.choice (one a)).toOrigin,fun a => (Classical.choice (one a)).first⟩,
    fun a => (Classical.choice (one a)).safe⟩

noncomputable def expand (v : D.Sound) : D.Expansion :=
  Classical.choose (D.can_expand (D.correct_fronts v)
    (m:=fun _ => false) ⟨fun _ _ => rfl,fun a => ⟨⟨0,(D.job a).2.positive⟩,rfl⟩⟩)

variable {D} (C : D.Trim)

theorem Trim.crop_fronts : C.body.fronts := by
  intro a
  let i := (C.body.job a).1
  let A := (C.body.job a).2
  obtain ⟨B,b,_,f⟩ := (C.cuts i).refinement (C.body.job_mem a)
  exact A.first_contact (D i) (C.cuts i).source (A.saved_of_subset _ b f)

namespace Expansion
variable (R : D.Expansion)
variable (label : (i : Fin g)→Fin (F i).order→Fin v) (slotOK : Fin g→Fin v→Bool)
    (edgeOK : Edge v→Bool)

noncomputable def table (a : Fin D.jobs.length) : AtomTemplate v g :=
  (R.origin a).sorted.template (D.job a).1 (label (D.job a).1) (slotOK (D.job a).1) edgeOK

noncomputable def rooted (a) : RootedBulk (R.table label slotOK edgeOK a) :=
  (R.origin a).rooted _ _ _ _

theorem free (a) : (R.table label slotOK edgeOK a).free=(D.job a).2.free.length :=
  (R.origin a).same.length_eq

theorem free_pos (a) : 0<(R.table label slotOK edgeOK a).free := (R.origin a).sorted.positive

theorem free_le (a) : (R.table label slotOK edgeOK a).free≤K := (R.origin a).sorted.small

theorem fixed_le (a) : (R.table label slotOK edgeOK a).fixed≤2 := (D.job a).2.boundary

theorem incident (a) : (R.table label slotOK edgeOK a).freeIncident :=
  (R.origin a).sorted.template_free_incident _ _ _ _

theorem attached (a) : (R.table label slotOK edgeOK a).attached := by
  let A := (R.origin a).sorted
  exact atom_tree_attached _ A.tree _ _ _ A.ports_small
    (fun i => ⟨A.child i,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩) _ _ _

theorem reserve_degree (a) (Z : AtomRealization (R.table label slotOK edgeOK a)) (x) :
    count Z.edges (fun e => backupTouches e x) ≤
      (if x∈Z.slots then K+1 else 0)+
      (if x∈(List.finRange (R.table label slotOK edgeOK a).fixed).map
        (R.table label slotOK edgeOK a).anchor then 2 else 0) :=
  tree_backup_degree_credit _ (R.origin a).sorted.tree K (R.origin a).sorted.small _ _
    (R.origin a).sorted.ports_small _ _ _ Z x

end Expansion

end BHPT.AtomPrep.AtomDecomposition

namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase
variable {g K w l N : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l N) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K N) (ok : ∀ i,(S.plans i).Allowed (C i))

theorem path_markable : (S.trim C high ok).body.markable (S.flagged C high ok) :=
  ⟨S.nonport C high ok,S.rootable C high ok⟩

noncomputable def expand : (S.trim C high ok).body.Expansion :=
  Classical.choose ((S.trim C high ok).body.can_expand (S.trim C high ok).crop_fronts
    (S.path_markable C high ok))

theorem expand_clean : (S.expand C high ok).clean (S.flagged C high ok) :=
  Classical.choose_spec ((S.trim C high ok).body.can_expand (S.trim C high ok).crop_fronts
    (S.path_markable C high ok))

end BHPT.AtomPrep.Parity.Program
