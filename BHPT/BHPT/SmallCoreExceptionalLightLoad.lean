module
public import BHPT.SmallCoreExceptionalLightPaid
public import BHPT.SmallCoreExceptionalLightMeasuredCredit
public import BHPT.SmallCoreExceptionalHeavyNativeGuard

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted DiffuseOwner

private theorem marked_load {α : Type} [DecidableEq α] (L sel aux : List α)
    (image : α→Fin w) (wt : α→Nat) (x : Fin w) :
    load ((L.filter (fun u=>decide (u∈sel∨u∈aux))).map
      (fun u=>(image u, if u∈sel then wt u else 0))) x =
      mass (L.filter (fun u=>decide (u∈sel))) (fun u=> if image u=x then wt u else 0) := by
  induction L with
  | nil => rfl
  | cons u tail ih =>
    by_cases s : u∈sel <;> by_cases a : u∈aux <;> by_cases h : image u=x <;>
      simp [load,mass,s,a,h] at ih ⊢ <;> grind

theorem site_book_weight {T : Tree} {H : Graph w} {L : List (Fin T.order)}
    (f : PartialEmbedding T.graph H L) (sel aux : List (Fin T.order)) (x : Fin w) :
    load (siteBook f sel aux) x=
      mass (L.filter (fun u=>decide (u∈sel))) (fun u=>if f.image u=x then tipCount T u else 0) :=
  marked_load L sel aux f.image (tipCount T) x

end BHPT.SmallCore.ExceptionalSelected.Light

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ExceptionalSelected.Light

variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

namespace HeavyDatedJob
variable {T : Tree} (J : Z.HeavyDatedJob T)

theorem sampled_subset_live : J.originalSelected⊆J.fullLive := by
  intro u h
  apply List.mem_append_left
  have a := (roster_split J.todo u).mpr (.inl (J.selectedExact.symm ▸ h))
  simpa only [List.map_reverse,List.mem_reverse] using a

theorem selected_not_old (u : Fin T.order) (sel : u∈J.originalSelected) : u∉J.old := by
  have both := List.nodup_append.mp (J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _))
  have a := (roster_split J.todo u).mpr (.inl (J.selectedExact.symm ▸ sel))
  have h : u∈J.todo.reverse.map Prod.fst := by simpa only [List.map_reverse,List.mem_reverse] using a
  exact fun old=>both.2.2 u h u old rfl

theorem tagged_original (e : CoreMove T.order) (em : e∈J.todo) :
    e.1∈J.originalSelected ↔ e.2=true := by
  have dup := (List.nodup_append.mp (J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _))).1
  have nd : (J.todo.map Prod.fst).Nodup :=
    (List.reverse_perm _).nodup_iff.mp (by simpa only [List.map_reverse] using dup)
  rw [←J.selectedExact]
  constructor
  · intro h
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp h
    have sameIndices (a b : CoreMove T.order) (ha : a∈J.todo) (hb : b∈J.todo) (key : a.1=b.1) : a=b := by
      obtain ⟨i,rfl⟩ := List.get_of_mem ha
      obtain ⟨j,rfl⟩ := List.get_of_mem hb
      have eq : ((J.todo.map Prod.fst)[i.val]'(by simp))=
                ((J.todo.map Prod.fst)[j.val]'(by simp)) := by
        simpa only [List.getElem_map,List.get_eq_getElem] using key
      have ij := nd.eq_of_getElem_eq (by simp) (by simp) eq
      exact congrArg J.todo.get (Fin.ext ij)
    rw [←sameIndices r e (List.mem_filter.mp rm).1 em eq]
    exact (List.mem_filter.mp rm).2
  · intro h
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨em,h⟩,rfl⟩

end HeavyDatedJob

namespace HeavyDatedJob.LightChoice.Payment
variable {T : Tree} {J : Z.HeavyDatedJob T} {E : List (Edge (m+1+p))}
  {Q W qBan wBan : List (Fin (m+1+p))}
  {C : HeavyDatedJob.LightChoice Z J E Q W qBan wBan} (B : C.Payment)

/-- The signed probe sees exactly the selected head load of the
same native paid original frame. Preinstalled auxiliary vertices
provide occupancy but no new selected weight. -/
theorem head_read (x : Fin (m+1+p)) :
    mass B.original.events (fun e=>if e.label=x then e.weight else 0)=
      forestLoad (J.originalSelected.map (fun u=>(B.original.last.frame.image u,tipCount T u))) x := by
  have pay := paid_load C.walk J.originalSelected J.originalAux x (J.tagged_original Z) J.fixedAux
    B.original.draws B.original.events B.original.last B.original.read
  rw [site_book_weight,site_book_weight] at pay
  have zero : J.old.filter (fun u=>decide (u∈J.originalSelected))=[] :=
    List.filter_eq_nil_iff.mpr (fun u um hd=>J.selected_not_old Z u (of_decide_eq_true hd) um)
  rw [zero,show mass ([] : List (Fin T.order)) _=0 from rfl,Nat.add_zero] at pay
  have exact : (J.fullLive.filter (fun u=>decide (u∈J.originalSelected))).Perm J.originalSelected := by
    have nd := J.fullCore.nodup_iff.mpr ((List.nodup_finRange _).filter _)
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (List.nodup_append.mp J.marked).1).mpr
    intro u
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h=>⟨J.sampled_subset_live Z h,h⟩⟩
  rw [pay]
  unfold forestLoad mass
  rw [List.map_map]
  exact (exact.map _).sum_nat

end HeavyDatedJob.LightChoice.Payment

namespace LightWorld
variable {fam : Family t} (jobs : ∀ i,Z.HeavyDatedJob (fam i))
  (S : Z.LightWorld (t:=t)) (oldPairs : ExceptionalSelected.HeavyPairBook t (Fin (m+1+p))) (i : Fin t)
  {Q W qBan wBan : List (Fin (m+1+p))} {C : HeavyDatedJob.LightChoice Z (jobs i) S.history Q W qBan wBan}
  (B : C.Payment)

def postNative : HeavyDateRoster.NativeGuard.PostNative Z (jobs i) (S.carrier Z oldPairs)
    ((S.advance Z jobs i B).carrier Z oldPairs) Q W wBan where
  embedding := B.original.last.frame
  fixed := B.original.last.kept
  centers := fun u h=>(B.centers u h).1
  donors := B.donors
  tape := B.paid
  headLoad := by
    intro x
    change S.oldLoad x+mass (S.paidMarks++B.original.events.map (LightMark.fromDate i)) (LightMark.single x)=_
    rw [mass_append_exact,←Nat.add_assoc]
    have e : mass (B.original.events.map (LightMark.fromDate i)) (LightMark.single x)=
        mass B.original.events (fun e=>if e.label=x then e.weight else 0) := by
      unfold mass
      rw [List.map_map]
      rfl
    rw [e,B.head_read Z x]
    rfl

end LightWorld
end BHPT.SmallCore.Regular.Layout
