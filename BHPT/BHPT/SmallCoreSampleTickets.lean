module
public import BHPT.SmallCoreSampleRun
public import BHPT.SmallCoreLeafPlan

@[expose] public section

/-! The sample is a subroster of the actual pending original leaves.
Sampling a parent moves all of its original leaf-copy IDs, not an
undifferentiated count or a guessed auxiliary edge. -/
namespace BHPT.SmallCore.SampleFactorial
open SafePairs

namespace Tickets
open MultiLeaf
variable {F : Family b} {H : Graph b} (P : Frames F H)

abbrev Copy := Fin (MultiLeaf.tape P).length

def parentOf (e : Copy P) : SmallCore.Site F :=
  let s := atCopy P e
  ⟨s.1,(P s.1).parent s.2⟩

def parentImage (s : SmallCore.Site F) : Fin b := (P s.1).placed.image s.2

def atParent (s : SmallCore.Site F) : List (Copy P) :=
  (List.finRange (MultiLeaf.tape P).length).filter fun e => decide (parentOf P e=s)

theorem at_parent_iff {s : SmallCore.Site F} {e : Copy P} :
    e∈atParent P s↔parentOf P e=s := by simp [atParent,List.mem_finRange]

theorem at_parent_nodup (s : SmallCore.Site F) : (atParent P s).Nodup :=
  (List.nodup_finRange _).filter _

theorem ticket_parent_names {s : SmallCore.Site F} {e : Copy P} (hit : e∈atParent P s) :
    (MultiLeaf.copies P).left e=s.1 ∧ (MultiLeaf.copies P).right e=parentImage P s := by
  have h := (at_parent_iff P).mp hit
  have left : (parentOf P e).1=s.1 := congrArg Sigma.fst h
  exact ⟨left,congrArg (parentImage P) h⟩

def sampleIDs (L : List (SmallCore.Site F)) : List (Copy P) := L.flatMap (atParent P)

theorem sample_id_iff {L : List (SmallCore.Site F)} {e : Copy P} :
    e∈sampleIDs P L↔parentOf P e∈L := by
  constructor
  · intro has
    obtain ⟨u,um,ue⟩ := List.mem_flatMap.mp has
    exact ((at_parent_iff P).mp ue).symm ▸ um
  · intro has
    exact List.mem_flatMap.mpr ⟨_,has,(at_parent_iff P).mpr rfl⟩

theorem sample_ids_nodup {L : List (SmallCore.Site F)} (nd : L.Nodup) : (sampleIDs P L).Nodup := by
  unfold sampleIDs
  apply List.pairwise_flatMap.mpr
  exact ⟨fun s _ => at_parent_nodup P s,nd.imp (fun ne a am c cm eq =>
    ne (((at_parent_iff P).mp am).symm.trans ((at_parent_iff P).mp (eq.symm ▸ cm))))⟩

def residualIDs (spent : List (Copy P)) : List (Copy P) :=
  (List.finRange (MultiLeaf.tape P).length).filter fun e => decide (e∉spent)

theorem residual_ids_nodup (spent : List (Copy P)) : (residualIDs P spent).Nodup :=
  (List.nodup_finRange _).filter _

theorem residual_id_iff {spent : List (Copy P)} {e : Copy P} :
    e∈residualIDs P spent↔e∉spent := by simp [residualIDs,List.mem_finRange]

theorem sample_preserved {L : List (SmallCore.Site F)} {spent : List (Copy P)}
    (save : ∀ e∈spent,parentOf P e∉L) : sampleIDs P L⊆residualIDs P spent := by
  intro e has
  exact (residual_id_iff P).mpr (fun pay => save e pay ((sample_id_iff P).mp has))

def sampleGraph (L : List (SmallCore.Site F)) : BipartiteCopies b b (sampleIDs P L).length :=
  (MultiLeaf.copies P).restrict (sampleIDs P L)

def residualGraph (spent : List (Copy P)) : BipartiteCopies b b (residualIDs P spent).length :=
  (MultiLeaf.copies P).restrict (residualIDs P spent)

theorem crossing_restrict {l r p : Nat} (G : BipartiteCopies l r p) (L : List (Fin p))
    (X : List (Fin l)) (Y : List (Fin r)) :
    ((G.restrict L).crossing X Y).length=
      (L.filter fun e => decide (G.left e∈X ∧ G.right e∉Y)).length := by
  have enum : (List.finRange L.length).map L.get=L := by
    apply List.ext_getElem
    · simp
    · intro i a c
      simp
  calc
    _=(((List.finRange L.length).map L.get).filter
        (fun e => decide (G.left e∈X ∧ G.right e∉Y))).length := by
      rw [List.filter_map,List.length_map]
      rfl
    _=_ := by rw [enum]

theorem crossing_mono {l r p : Nat} (G : BipartiteCopies l r p) {L M : List (Fin p)}
    (nd : L.Nodup) (sub : L⊆M) (X : List (Fin l)) (Y : List (Fin r)) :
    ((G.restrict L).crossing X Y).length≤((G.restrict M).crossing X Y).length := by
  rw [crossing_restrict,crossing_restrict]
  have kept : (L.filter fun e => decide (G.left e∈X ∧ G.right e∉Y)).Nodup := nd.filter _
  exact kept.length_le_of_subset (fun e h =>
    List.mem_filter.mpr ⟨sub (List.mem_filter.mp h).1,(List.mem_filter.mp h).2⟩)

theorem residual_crossing_ge_sample {L : List (SmallCore.Site F)} {spent : List (Copy P)}
    (nd : L.Nodup) (save : ∀ e∈spent,parentOf P e∉L) (X Y : List (Fin b)) :
    ((sampleGraph P L).crossing X Y).length≤((residualGraph P spent).crossing X Y).length :=
  crossing_mono (MultiLeaf.copies P) (sample_ids_nodup P nd) (sample_preserved P save) X Y

end Tickets
end BHPT.SmallCore.SampleFactorial
