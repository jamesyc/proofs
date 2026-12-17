module
public import BHPT.PathCaseAP3Bridge
public import BHPT.AtomDecompOpenEdges
public import BHPT.AtomBulkFinishProtected

@[expose] public section

/-! The genuinely late exact exterior does not incur arbitrary
raw-graph and raw-slot losses. Ordinary/backup entries were paid only
on keep coordinates, while the raw reserve is their complement.
Only the fixed, actual installed scaffold can remove a raw address. -/
namespace BHPT.AtomPrep.AtomDecomposition.Trim
open BHPT.Coins BHPT.Nibble BHPT.SmallCore BHPT.PathCase BHPT.AtomPrep.PinMerge
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    (C : D.Trim) (I : D.Installed v) (P : PaidOrdinaryAtoms (C.templates I))

def anchorSites (i : Fin g) : List (Fin v) := (D i).anchors.map (I.label i)

def anchorOwners (x : Fin v) : List (Fin g) :=
  (List.finRange g).filter (fun i => (anchorSites I i).contains x)

def allowOutsideAnchors (i : Fin g) (x : Fin v) : Bool := !(anchorSites I i).contains x

theorem allowed_ordinary
    (ω : RawThin.Address v g→Bool)
    (kept : ∀ z∈P.choices.flatMap AtomChoice.slots,RawThin.realKeep ω (guestSlotPort z.1 z.2)=true)
    (i : Fin g) (x : Fin (F i).order) (hx : ¬(C.cuts i).out x) :
    (rawAllowed (RawThin.raw ω) i (C.image I P i x) &&
      allowOutsideAnchors I i (C.image I P i x))=false := by
  apply Bool.eq_false_iff.mpr
  intro trueBoth
  obtain ⟨raw,shield⟩ := Bool.and_eq_true_iff.mp trueBoth
  by_cases a : x∈(D i).anchors
  · have eq := C.at_anchor I P a
    rw [eq] at shield
    have mem : I.label i x∈anchorSites I i := List.mem_map.mpr ⟨x,a,rfl⟩
    simp [allowOutsideAnchors,mem] at shield
  · obtain ⟨c,hi⟩ := C.cell_exists hx a
    have p := C.slot_mem I P c
    rw [hi] at p
    have image := C.at_ordinary I P hi
    rw [image] at raw
    have m := List.mem_flatMap.mpr ⟨_,P.pick_mem c.1,p⟩
    exact Bool.false_ne_true ((RawThin.slot_real ω i _ raw).symm.trans (kept _ m))

theorem raw_guard_row (ω : RawThin.Address v g→Bool) (i : Fin g) :
    edits (List.finRange v) (rawAllowed (RawThin.raw ω) i)
      (fun x => rawAllowed (RawThin.raw ω) i x && allowOutsideAnchors I i x)≤(D i).anchors.length := by
  rw [←List.length_map (f:=I.label i)]
  refine edits_charge (List.nodup_finRange v) _ _ (fun x _ h => ?_)
  change x∈anchorSites I i
  apply Classical.byContradiction
  intro no
  exact h (by simp [allowOutsideAnchors,no])

theorem raw_guard_column (ω : RawThin.Address v g→Bool) (x : Fin v) :
    edits (List.finRange g) (fun i => rawAllowed (RawThin.raw ω) i x)
      (fun i => rawAllowed (RawThin.raw ω) i x && allowOutsideAnchors I i x)≤(anchorOwners I x).length := by
  refine edits_charge (List.nodup_finRange g) _ _ (fun i _ h => ?_)
  refine List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr ?_⟩
  apply Classical.byContradiction
  intro no
  exact h (by simp [allowOutsideAnchors,no])

theorem lost_raw_edges
    (ω : RawThin.Address v g→Bool)
    (kept : ∀ e∈P.choices.flatMap AtomChoice.edges,RawThin.realKeep ω (physicalPort e)=true) :
    Remove (rawGraph (RawThin.raw ω)) (C.residual I P)⊆I.receipts.map AtomPriorReceipt.paid := by
  intro e em
  obtain ⟨raw,unpaid⟩ := Hall.mem_without.mp em
  have r : RawThin.raw ω (.inl e)=true := (List.mem_filter.mp raw).2
  have hold : RawThin.realKeep ω (physicalPort e)=false := by
    rw [RawThin.physical_real] at r
    simpa using r
  apply Classical.byContradiction
  intro notPrior
  have notBulk : e∉P.choices.flatMap AtomChoice.edges := fun m =>
    Bool.false_ne_true (hold.symm.trans (kept e m))
  exact unpaid (List.mem_filter.mpr ⟨Edge.mem_complete _,decide_eq_true ⟨notPrior,notBulk⟩⟩)

theorem lost_raw_edge_cap (ω : RawThin.Address v g→Bool)
    (kept : ∀ e∈P.choices.flatMap AtomChoice.edges,RawThin.realKeep ω (physicalPort e)=true)
    (x : Fin v) : edgeIncidence x (Remove (rawGraph (RawThin.raw ω)) (C.residual I P))≤
      edgeIncidence x (I.receipts.map AtomPriorReceipt.paid) := by
  simp only [edgeIncidence]
  have nd : (Remove (rawGraph (RawThin.raw ω)) (C.residual I P)).Nodup :=
    Hall.without_nodup (rawGraph (RawThin.raw ω)).nodup
  exact List.Nodup.length_le_of_subset (nd.filter _) (fun e he =>
    List.mem_filter.mpr ⟨C.lost_raw_edges I P ω kept (List.mem_filter.mp he).1,(List.mem_filter.mp he).2⟩)

end BHPT.AtomPrep.AtomDecomposition.Trim
