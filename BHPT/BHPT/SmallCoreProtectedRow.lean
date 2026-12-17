module
public import BHPT.SmallCoreSlotDual

@[expose] public section

/-! Complete a reserve ordinary row directly from observed
forest-contact caps. The inputs are actual original vertices, physical
remaining row edges and the distinguished reserve slots. -/
namespace BHPT.SmallCore

namespace Hall.Selection
variable {α β : Type} [DecidableEq β]

/-- On equal-size finite shores, the SDR is onto the listed right
shore. This is proved with deletion and the exact left cardinality. -/
theorem hits_all {r : α→β→Prop} {A : List α} {B : List β}
    (P : Selection r A B) (A_nodup : A.Nodup) (size : A.length=B.length) :
    ∀ y∈B, ∃ x : {x : α // x∈A}, P.pick x=y := by
  let covered := A.attach.map P.pick
  have mapped : (A.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have source : A.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) mapped
  have distinct : covered.Nodup :=
    List.pairwise_map.mpr (source.imp (fun ne eq => ne (P.injective eq)))
  intro b hb
  apply Classical.byContradiction
  intro no
  have inclusion : covered⊆B.erase b := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    exact (List.mem_erase_of_ne (fun eq => no ⟨a,eq⟩)).mpr (P.legal a).1
  have h := distinct.length_le_of_subset inclusion
  change (A.attach.map P.pick).length≤(B.erase b).length at h
  rw [List.length_map,List.length_attach,List.length_erase_of_mem hb] at h
  have ne := List.length_pos_of_mem hb
  omega

noncomputable def reverse {r : α→β→Prop} {A : List α} {B : List β}
    (P : Selection r A B) (A_nodup : A.Nodup) (size : A.length=B.length) :
    Selection (fun b a => r a b) B A := by
  let get (b : {x : β // x∈B}) := Classical.choose (P.hits_all A_nodup size b.val b.property)
  have eq (b : {x : β // x∈B}) : P.pick (get b)=b.val :=
    Classical.choose_spec (P.hits_all A_nodup size b.val b.property)
  refine ⟨fun b => (get b).val,?_,?_⟩
  · intro b
    refine ⟨(get b).property,?_⟩
    rw [←eq b]
    exact (P.legal (get b)).2
  · intro b c h
    have same : get b=get c := Subtype.ext h
    exact Subtype.ext ((eq b).symm.trans ((congrArg P.pick same).trans (eq c)))

end Hall.Selection

namespace SlotJoin

private theorem misses_for_row_edge {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (L : List (Edge v)) (g : Edge w)
    [DecidableRel (fun (t : Edge w) (e : Edge v) => Compatible f e t)] :
    RowHall.rowMissing L (fun t e => Compatible f e t) g = slotFailures f L g := by
  classical
  unfold RowHall.rowMissing slotFailures
  congr 1
  funext e
  by_cases h : Compatible f e g <;> simp [h]

private theorem misses_for_original_slot {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (R : List (Edge w)) (e : Edge v)
    [DecidableRel (fun (t : Edge w) (e : Edge v) => Compatible f e t)] :
    RowHall.slotMissing R (fun t u => Compatible f u t) e = rowFailures f R e := by
  classical
  unfold RowHall.slotMissing rowFailures
  congr 1
  funext g
  by_cases h : Compatible f e g <;> simp [h]

theorem induced_subroster {T : Tree} {K : Nat} {L reserve : List (Edge T.order)}
    (slots : InducedSlots T K L) (pn : reserve.Nodup) (ps : reserve⊆L) :
    InducedSlots T K reserve :=
  ⟨pn,fun _ h => slots.originalLow (ps h),
    fun e he f hf ne => slots.separated e (ps he) f (ps hf) ne⟩

/-- Both margins of the reserve Hall step are consequences of the
observed forest-contact ledger, not hypotheses on a preexisting matching.
The only finite matching assumed is that the physical row itself has
disjoint endpoints, as required when it was built from a layer. -/
theorem protected_from_contacts (T : Tree) {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) (K : Nat) {L reserve : List (Edge T.order)}
    (slots : InducedSlots T K L) (pn : reserve.Nodup) (ps : reserve⊆L)
    (R bad : List (Edge w)) (rn : R.Nodup) (bn : bad.Nodup) (bs : bad⊆R)
    (matching : physicalMatching R) (available : R⊆H.edges) (size : L.length=R.length)
    (forest : List (Fin T.order)) (fn : forest.Nodup)
    (onlyForest : ∀ x∈old, ∀ a∈vertices R, ¬H.Adj a (f.image x) → x∈forest)
    (j d : Nat) (localCap : ∀ x∈forest,(targets f R x).length≤j) (dl : (2*K)*j≤d)
    (margin : bad.length=R.length ∨ 2*d+bad.length<R.length)
    (protectedCap : ∀ g∈bad, bad.length+badContactMass T reserve forest (badAt f g.low)+
       badContactMass T reserve forest (badAt f g.high)≤reserve.length)
    (ordinaryCap : ∀ g∈R, g∉bad → badContactMass T L forest (badAt f g.low)+
       badContactMass T L forest (badAt f g.high)≤d) :
    Nonempty (Hall.Selection (Compatible f) L R) := by
  classical
  let r (g : Edge w) (e : Edge T.order) := Compatible f e g
  letI : DecidableRel r := fun _ _ => Classical.propDecidable _
  have availableForest (g : Edge w) (hg : g∈R) (x : Fin T.order) (hx : x∈old)
      (a : Fin w) (ha : endpoint g a) (missing : ¬H.Adj a (f.image x)) : x∈forest :=
    onlyForest x hx a (mem_vertices.mpr ⟨g,hg,ha⟩) missing
  have guard (g : Edge w) (hg : g∈bad) : bad.length≤(RowHall.eligible reserve r g).length := by
    have claim := failures_le_contact_mass T f (induced_subroster slots pn ps) forest g
      (available (bs hg)) (availableForest g (bs hg))
    have capacity := protectedCap g hg
    have split := Graph.length_filter_split reserve (fun e => decide (r g e))
    change (RowHall.eligible reserve r g).length+(RowHall.rowMissing reserve r g).length=
      reserve.length at split
    rw [misses_for_row_edge f reserve g] at split
    omega
  have ordinary (g : Edge w) (hg : g∈R) (notBad : g∉bad) : (RowHall.rowMissing L r g).length≤d := by
    rw [misses_for_row_edge f L g]
    exact Nat.le_trans
      (failures_le_contact_mass T f slots forest g (available hg) (availableForest g hg))
      (ordinaryCap g hg notBad)
  have other (e : Edge T.order) (he : e∈L) : (RowHall.slotMissing R r e).length≤d := by
    rw [misses_for_original_slot f R e]
    exact Nat.le_trans
      (rows_le_slot_degree T f R rn matching available forest fn onlyForest j K localCap slots he) dl
  obtain ⟨assigned⟩ := RowHall.row_from_protected R L bad reserve r d rn slots.distinct bn pn
    bs ps size.symm margin guard ordinary other
  exact ⟨assigned.reverse rn size.symm⟩

end SlotJoin
end BHPT.SmallCore
