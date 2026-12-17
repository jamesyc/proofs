module
public import BHPT.AtomDecompMindex

@[expose] public section

/-! Pull an actual row assignment, with all slot and undirected edge
receipts, back through the pre-exposure permutation. -/
namespace BHPT.AtomPrep.OriginalAtom.Origin
open Decomp SmallCore.GuestEmbedding
variable {T : Tree} {K v g : Nat} {A : OriginalAtom T K} (R : A.Origin)
    {i : Fin g} {label : Fin T.order→Fin v} {s : Fin v→Bool} {d : Edge v→Bool}

noncomputable def decode (Q : AtomRealization (R.sorted.template i label s d)) :
    AtomRealization (A.template i label s d) where
  embedding := comp R.embedding Q.embedding
  attends := by
    intro h
    change Q.embedding.toFun (R.point (Fin.natAdd A.free.length h))=_
    exact (congrArg Q.embedding.toFun (R.fixed_point h)).trans (Q.attends h)
  slotsAllowed := by
    intro x
    change s (Q.embedding.toFun (R.point (Fin.castAdd A.fixed.length x)))=true
    exact (congrArg (fun n => s (Q.embedding.toFun n)) (R.free_point x)).trans
      (Q.slotsAllowed (R.up x))
  edgesAllowed := by
    intro e m
    exact (congrArg d (map_comp R.embedding Q.embedding e)).trans
      (Q.edgesAllowed _ (R.in_table e m))

variable (Q : AtomRealization (R.sorted.template i label s d))

theorem decode_free (x : Fin A.free.length) : (R.decode Q).atFree x=Q.atFree (R.up x) :=
  congrArg Q.embedding.toFun (R.free_point x)

theorem encode_free (x : Fin R.sorted.free.length) : (R.decode Q).atFree (R.down x)=Q.atFree x := by
  rw [R.decode_free,R.up_down]

theorem decode_slots : (R.decode Q).slots.Perm Q.slots := by
  apply (List.perm_ext_iff_of_nodup (R.decode Q).slots_distinct Q.slots_distinct).mpr
  intro y
  constructor
  · intro m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨R.up x,List.mem_finRange _,(R.decode_free Q x).symm⟩
  · intro m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_map.mpr ⟨R.down x,List.mem_finRange _,R.encode_free Q x⟩

theorem decode_edges : (R.decode Q).edges.Perm Q.edges := by
  have h := R.all_internal.map (Edge.map Q.embedding)
  erw [List.map_map] at h
  have eq : Edge.map (comp R.embedding Q.embedding)=Edge.map Q.embedding ∘ Edge.map R.embedding :=
    funext (map_comp _ _)
  change (A.graph.edges.map (Edge.map (comp R.embedding Q.embedding))).Perm _
  erw [eq]
  exact h

end BHPT.AtomPrep.OriginalAtom.Origin

namespace BHPT.AtomPrep.AtomDecomposition

variable {v g K : Nat} {F : Family g} (D : AtomDecomposition F K)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (slotOK : Fin g→Fin v→Bool)
    (edgeOK : Edge v→Bool)

/-- Definitionally the existing S templates or the existing
P templates, depending only on the decomposition before reordering. -/
noncomputable def native (a : Fin D.jobs.length) : AtomTemplate v g :=
  (D.job a).2.template (D.job a).1 (label (D.job a).1) (slotOK (D.job a).1) edgeOK

namespace Expansion
variable {D} (R : D.Expansion)
variable {label slotOK edgeOK}

noncomputable def toNative (a : AtomChoice (R.table label slotOK edgeOK)) :
    AtomChoice (D.native label slotOK edgeOK) :=
  ⟨a.1,(R.origin a.1).decode a.2⟩

theorem toNative_edges (a : AtomChoice (R.table label slotOK edgeOK)) :
    (R.toNative a).edges.Perm a.edges := (R.origin a.1).decode_edges a.2

theorem toNative_slots (a : AtomChoice (R.table label slotOK edgeOK)) :
    (R.toNative a).slots.Perm a.slots :=
  ((R.origin a.1).decode_slots a.2).map (fun y => ((D.job a.1).1,y))

theorem rows_edges (L : List (AtomChoice (R.table label slotOK edgeOK))) :
    ((L.map R.toNative).flatMap AtomChoice.edges).Perm (L.flatMap AtomChoice.edges) := by
  induction L with
  | nil => exact .refl _
  | cons a L ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    exact (R.toNative_edges a).append ih

theorem rows_slots (L : List (AtomChoice (R.table label slotOK edgeOK))) :
    ((L.map R.toNative).flatMap AtomChoice.slots).Perm (L.flatMap AtomChoice.slots) := by
  induction L with
  | nil => exact .refl _
  | cons a L ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    exact (R.toNative_slots a).append ih

variable (Q : PaidOrdinaryAtoms (R.table label slotOK edgeOK))

noncomputable def pay : PaidOrdinaryAtoms (D.native label slotOK edgeOK) where
  choices := Q.choices.map R.toNative
  allJobs := by rw [List.map_map]; exact Q.allJobs
  edgesDistinct := (R.rows_edges Q.choices).nodup_iff.mpr Q.edgesDistinct
  slotsDistinct := (R.rows_slots Q.choices).nodup_iff.mpr Q.slotsDistinct

theorem pick (a : Fin D.jobs.length) :
    (R.pay Q).pick a=(R.origin a).decode (Q.pick a) :=
  ((R.pay Q).pick_eq a _ (List.mem_map.mpr ⟨⟨a,Q.pick a⟩,Q.pick_mem a,rfl⟩)).symm

theorem actual (a : Fin D.jobs.length) (t : Fin (D.job a).2.free.length) :
    ((R.pay Q).pick a).atFree t=(Q.pick a).atFree ((R.origin a).up t) := by
  rw [R.pick]
  exact (R.origin a).decode_free _ _

theorem physical (e : Edge v) : paidPhysical (R.pay Q) e=paidPhysical Q e := by
  let p := (R.rows_edges Q.choices).mem_iff (a:=e)
  unfold paidPhysical
  exact ite_congr (propext p) (fun _ => rfl) (fun _ => rfl)

variable (label slotOK edgeOK)

theorem deficit_eq (mask : AtomDeficit v g) (a) :
    atomDeficitMask (R.table label slotOK edgeOK) mask a =
      atomDeficitMask (D.native label slotOK edgeOK) mask a := by
  cases mask <;> rfl

theorem boundary {t} (h : BulkBoundaryCap (D.native label slotOK edgeOK) t) :
    BulkBoundaryCap (R.table label slotOK edgeOK) t :=
  ⟨h.guest,h.linked⟩

end Expansion
end BHPT.AtomPrep.AtomDecomposition
