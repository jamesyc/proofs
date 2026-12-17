module
public import BHPT.AtomBulkFinishSites

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j → AtomTemplate v g}

namespace BulkWatch

open scoped Classical in
noncomputable def indexBy {α : Type} (site : α → BulkSite v g j)
    (inj : ∀ {x y},site x=site y→x=y) (L : List α) (nd : L.Nodup)
    (f : α → AtomChoice S → Rat) : BulkWatch S where
  sites := L.map site
  distinct := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (inj eq)))
  coeff x t := if h : ∃ z,site z=x then f (Classical.choose h) t else 0

theorem indexBy_coeff {α : Type} (site : α → BulkSite v g j)
    (inj : ∀ {x y},site x=site y→x=y) (L : List α) (nd : L.Nodup)
    (f : α → AtomChoice S → Rat) (z : α) (t : AtomChoice S) :
    (indexBy site inj L nd f).coeff (site z) t = f z t := by
  have h : ∃ y, site y = site z := ⟨z,rfl⟩
  unfold indexBy
  dsimp only
  rw [dite_eq_left h,inj (Classical.choose_spec h)]

theorem indexBy_bounded {α : Type} (site : α → BulkSite v g j)
    (inj : ∀ {x y},site x=site y→x=y) (L : List α) (nd : L.Nodup)
    (f : α → AtomChoice S → Rat) (C : Rat) (h : ∀ z∈L,∀ t,Box (f z t) C) :
    (indexBy site inj L nd f).bounded C := by
  intro x hx t
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  rw [indexBy_coeff]
  exact h z hz t

theorem indexBy_perTuple {α : Type} (site : α → BulkSite v g j)
    (inj : ∀ {x y},site x=site y→x=y) (L : List α) (nd : L.Nodup)
    (f : α → AtomChoice S → Rat) (t : AtomChoice S) :
    (indexBy site inj L nd f).perTuple t =
      (L.map fun z => if site z∈t.2.footprint t.1 then f z t else 0).sum := by
  have eq : (indexBy site inj L nd f).sites = L.map site := rfl
  unfold perTuple
  rw [eq,List.map_map]
  simp only [Function.comp_def,indexBy_coeff]

end BulkWatch

def slotSite (j : Nat) (z : Fin g × Fin v) : BulkSite v g j := freeSlotToken j z.1 z.2

theorem slotSite_injective {z z' : Fin g × Fin v} (h : slotSite j z = slotSite j z') : z=z' :=
  Prod.ext (free_slot_token_inj h).1 (free_slot_token_inj h).2

noncomputable def slotWatch (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) : BulkWatch S :=
  BulkWatch.indexBy (slotSite j) slotSite_injective L nd
    (fun z t => w z.1 z.2 * markedSlot mark z.1 z.2 t)

theorem slotWatch_bounded (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) (C : Rat) (C0 : 0≤C)
    (b : ∀ z∈L,Box (w z.1 z.2) C) : (slotWatch L nd mark w).bounded C := by
  apply BulkWatch.indexBy_bounded
  intro z hz t
  dsimp only [markedSlot]
  split
  · rw [Rat.mul_one]; exact b z hz
  · rw [Rat.mul_zero]; constructor <;> grind

theorem slotWatch_perTuple (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) (t : AtomChoice S) :
    (slotWatch L nd mark w).perTuple t =
      (L.map fun z => w z.1 z.2 * markedSlot mark z.1 z.2 t).sum := by
  unfold slotWatch
  rw [BulkWatch.indexBy_perTuple]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  split
  · rfl
  · next off =>
    have none : ¬tupleMark mark z.1 z.2 t := by
      rintro ⟨who,p,_,eq⟩
      exact off ((t.2.exact_guest_slot t.1 z.1 z.2).mpr
        ⟨who,List.mem_map.mpr ⟨p,List.mem_finRange _,eq⟩⟩)
    rw [markedSlot,ite_eq_right none,Rat.mul_zero]

open scoped Classical in
theorem slotWatch_paid (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat) (P : PaidOrdinaryAtoms S) :
    (slotWatch L nd mark w).cost P.choices =
      (L.map fun z => if paidMark P mark z.1 z.2 then w z.1 z.2 else 0).sum := by
  let f (t : AtomChoice S) (z : Fin g × Fin v) := w z.1 z.2 * markedSlot mark z.1 z.2 t
  have e : (slotWatch L nd mark w).perTuple = fun t => (L.map (f t)).sum :=
    funext (slotWatch_perTuple L nd mark w)
  rw [BulkWatch.cost,e,rat_sum_map_swap P.choices L f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  unfold f
  rw [rat_sum_map_scale,paid_marked_slot]
  split <;> simp [Rat.mul_zero,Rat.mul_one]

theorem slotWatch_mean (L : List (Fin g × Fin v)) (nd : L.Nodup)
    (mark : BulkMark S) (w : Fin g → Fin v → Rat)
    (T : List (AtomChoice S)) (p : Fin T.length → Rat) :
    (slotWatch L nd mark w).mean T p =
      (L.map fun z => w z.1 z.2 * ((List.finRange T.length).map
        (fun e => p e * markedSlot mark z.1 z.2 T[e.val])).sum).sum := by
  let f (e : Fin T.length) (z : Fin g × Fin v) := w z.1 z.2 * (p e * markedSlot mark z.1 z.2 T[e.val])
  have eq (e : Fin T.length) :
      p e * (slotWatch L nd mark w).perTuple T[e.val] = (L.map (f e)).sum := by
    rw [slotWatch_perTuple,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    dsimp [f]
    grind
  unfold BulkWatch.mean
  rw [List.map_congr_left (fun e _ => eq e),rat_sum_map_swap (List.finRange T.length) L f]
  simp only [f,rat_sum_map_scale]

noncomputable def edgeWatch (S : Fin j → AtomTemplate v g) (L : List (Edge v)) (nd : L.Nodup)
    (w : Edge v → Rat) : BulkWatch S :=
  BulkWatch.indexBy (physicalToken j) physical_token_inj L nd (fun e _ => w e)

theorem edgeWatch_bounded (S : Fin j → AtomTemplate v g) (L : List (Edge v)) (nd : L.Nodup)
    (w : Edge v → Rat) (C : Rat) (b : ∀ e∈L,Box (w e) C) : (edgeWatch S L nd w).bounded C :=
  BulkWatch.indexBy_bounded _ _ _ _ _ C (fun e h _ => b e h)

theorem edgeWatch_perTuple (L : List (Edge v)) (nd : L.Nodup)
    (w : Edge v → Rat) (t : AtomChoice S) :
    (edgeWatch S L nd w).perTuple t =
      (L.map fun e => if e∈t.edges then w e else 0).sum := by
  unfold edgeWatch
  rw [BulkWatch.indexBy_perTuple]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases b : e ∈ t.edges
  · rw [ite_eq_left ((t.2.exact_physical t.1 e).mpr b),ite_eq_left b]
  · rw [ite_eq_right (fun h => b ((t.2.exact_physical t.1 e).mp h)),ite_eq_right b]

theorem edgeWatch_paid (L : List (Edge v)) (nd : L.Nodup)
    (w : Edge v → Rat) (P : PaidOrdinaryAtoms S) :
    (edgeWatch S L nd w).cost P.choices =
      (L.map fun e => w e * (paidPhysical P e:Rat)).sum := by
  let f (t : AtomChoice S) (e : Edge v) := if e∈t.edges then w e else 0
  have eq : (edgeWatch S L nd w).perTuple = fun t => (L.map (f t)).sum :=
    funext (edgeWatch_perTuple L nd w)
  rw [BulkWatch.cost,eq,rat_sum_map_swap P.choices L f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [←paid_physical_indicator,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp [f]
  split <;> simp [Rat.mul_zero,Rat.mul_one]

theorem edgeWatch_mean (L : List (Edge v)) (nd : L.Nodup)
    (w : Edge v → Rat) (T : List (AtomChoice S)) (p : Fin T.length → Rat) :
    (edgeWatch S L nd w).mean T p =
      (L.map fun e => w e * rowStock (initial (atomChoiceHypergraph T)) (physicalToken j e) p).sum := by
  let f (k : Fin T.length) (e : Edge v) := w e * (if e∈T[k.val].edges then p k else 0)
  have eq (k : Fin T.length) : p k * (edgeWatch S L nd w).perTuple T[k.val] =
      (L.map (f k)).sum := by
    rw [edgeWatch_perTuple,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    dsimp [f]
    split <;> simp [Rat.mul_zero,Rat.mul_comm]
  unfold BulkWatch.mean
  rw [List.map_congr_left (fun k _ => eq k),rat_sum_map_swap (List.finRange T.length) L f]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  dsimp only [f]
  rw [rat_sum_map_scale,rowStock,tracked_initial_support,sum_filter_as_ite]
  apply congrArg (fun z => w e * z)
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have iff : decide (physicalToken j e∈(atomChoiceHypergraph T).support k)=true ↔ e∈T[k.val].edges :=
    ⟨fun h => (T[k.val].2.exact_physical T[k.val].1 e).mp (of_decide_eq_true h),
     fun h => decide_eq_true ((T[k.val].2.exact_physical T[k.val].1 e).mpr h)⟩
  by_cases b : e ∈ T[k.val].edges
  · rw [ite_eq_left b,ite_eq_left (iff.mpr b)]
  · rw [ite_eq_right b,ite_eq_right (fun h => b (iff.mp h))]

end BHPT.AtomPrep
