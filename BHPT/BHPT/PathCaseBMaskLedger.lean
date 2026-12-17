module
public import BHPT.PathCaseParityAB
public import BHPT.PathCaseStageB

@[expose] public section

/-! The Stage-B mask is the actual trimmed Stage-A mask minus the actual
paid leaf slots. Each change is billed to one original leaf. -/
namespace BHPT.PathCase
open BHPT.SmallCore

theorem edits_chain (W : List α) (f g h : α → Bool) :
    edits W f h ≤ edits W f g + edits W g h := by
  induction W with
  | nil => simp [edits]
  | cons x W ih =>
    cases hf : f x <;> cases hg : g x <;> cases hh : h x <;>
      simp [edits,hf,hg,hh] at ih ⊢ <;> omega

theorem edits_charge {α : Type} {W V : List α} (nd : W.Nodup) (f g : α→Bool)
    (h : ∀ x∈W,f x≠g x→x∈V) : edits W f g ≤ V.length := by
  rw [edits,List.countP_eq_length_filter]
  have nd' : (W.filter fun x => f x != g x).Nodup := nd.filter _
  exact nd'.length_le_of_subset (fun x hx => by
    obtain ⟨hw,hx⟩ := List.mem_filter.mp hx
    exact h x hw (by simpa using hx))

namespace LeafRoster
variable {v g : Nat} {L : LeafRoster v g} {H : Graph v}
  {P : List (Fin v × Fin v)} {PC q : Nat} (R : BReceipt (L:=L) (H:=H) P PC q)

def BReceipt.free (i : Fin g) (x : Fin v) : Bool :=
  L.allowed i x && !(R.bills.map Bill.slot).contains (i,x)

theorem BReceipt.free_iff (i : Fin g) (x : Fin v) :
    R.free i x=true ↔ L.allowed i x=true ∧ (i,x)∉R.bills.map Bill.slot := by
  simp [BReceipt.free]

theorem BReceipt.free_row_debit (i : Fin g) :
    edits (List.finRange v) (L.allowed i) (R.free i) ≤ L.guestCount i := by
  refine Nat.le_trans (edits_charge (List.nodup_finRange v) _ _
    (V:=L.blockedGuest H R.bills i) ?_) (L.blockedGuest_length H R.paid.leaves i)
  intro x _ c
  have m : (i,x)∈R.bills.map Bill.slot := by
    apply Classical.byContradiction
    intro nm
    exact c (by simp [BReceipt.free,nm])
  obtain ⟨D,dm,eq⟩ := List.mem_map.mp m
  have de : L.guest D.leaf=i ∧ D.head=x :=
    ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  exact List.mem_map.mpr ⟨D,List.mem_filter.mpr ⟨dm,by simp [de.1]⟩,de.2⟩

theorem BReceipt.free_column_debit (x : Fin v) (I : List (Fin g)) (nd : I.Nodup) :
    edits I (fun i => L.allowed i x) (fun i => R.free i x) ≤ L.headCount H R.bills x := by
  let V := (R.bills.filter fun d => d.head==x).map fun d => L.guest d.leaf
  have c : V.length=L.headCount H R.bills x := by simp [V,headCount,List.countP_eq_length_filter]
  rw [←c]
  refine edits_charge nd _ _ (fun i _ e => ?_)
  have m : (i,x)∈R.bills.map Bill.slot := by
    apply Classical.byContradiction
    intro nm
    exact e (by simp [BReceipt.free,nm])
  obtain ⟨D,dm,eq⟩ := List.mem_map.mp m
  have de : L.guest D.leaf=i ∧ D.head=x :=
    ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  exact List.mem_map.mpr ⟨D,List.mem_filter.mpr ⟨dm,by simp [de.2]⟩,de.1⟩

theorem BReceipt.graph_debit (x : Fin v) :
    edits (List.finRange v) (AdjBit H x) (AdjBit R.residual x)≤PC+q+1 := by
  have mem (e : Edge v) :
      e∈R.residual.edges ↔ e∈(GraphRemainder H (R.bills.map Bill.edge)).edges := by
    change e∈R.residual.edges ↔ e∈Hall.without H.edges (R.bills.map Bill.edge)
    rw [Hall.mem_without]
    constructor
    · intro he
      have hm := R.exact.symm.subset (List.mem_append_left _ he)
      have allN := R.exact.nodup_iff.mp H.nodup
      have no := (List.nodup_append.mp allN).2.2
      exact ⟨hm,fun b => no e he e b rfl⟩
    · intro ⟨hm,nb⟩
      exact (List.mem_append.mp (R.exact.subset hm)).resolve_right nb
  have eq : AdjBit R.residual x=AdjBit (GraphRemainder H (R.bills.map Bill.edge)) x := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [adjBit_true,adjBit_true]
    exact ⟨fun ⟨e,he,hw⟩ => ⟨e,(mem e).mp he,hw⟩,fun ⟨e,he,hw⟩ => ⟨e,(mem e).mpr he,hw⟩⟩
  rw [eq]
  exact Nat.le_trans (degree_edits H _ x _ (List.nodup_finRange v)) (R.degree x)

end LeafRoster
end BHPT.PathCase
