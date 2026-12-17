module
public import BHPT.AtomBulkFinishShadow
public import BHPT.AtomDecompTbundle

@[expose] public section

/-! # The actual ordinary census

The jobs are the sorted original jobs (or their trimmed versions),
not a separately indexed set of possible tests. A board records the
bank experiment and the admitted entry at each of those jobs.
Neither its fields nor the hypotheses below require pressure or
a realized matching. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}


structure BulkBoard (R : D.Expansion) (v c : Nat) where
  label : (i : Fin g)→Fin (F i).order→Fin v
  slots : Fin g→Fin v→Bool
  edges : Edge v→Bool
  paint : BulkPaint v g c
  ink : BulkInk c
  reach : Nat
  degree : Nat
  edits : Nat
  p : Rat
  floor : Rat
  amp : Rat
  δ : Rat
  error : Rat
  ε : Rat
  μ : Rat
  rate : (v:Rat)*p≤amp
  bank : PublicBulk paint K degree edits reach amp floor
  status : BulkStatus v g
  tape : BulkTape v g c
  window : BulkWindow bank status tape δ error ε μ
  sparse : SparsePalette v g
  supply : InkSupply paint ink (sparse.ground bank.roster reach) floor
  prior : Fin D.jobs.length→Trace v
  cell : ∀ a, BulkLocal (R.table label slots edges a) paint ink (rosterHome bank.roster) reach p floor
  shape : ∀ a,(cell a).root=R.rooted label slots edges a
  space : ∀ a,(cell a).ground=(sparse.withEarlier bank.roster reach (prior a)).ground bank.roster reach
  admitted : ∀ a,bank.Active status tape ((cell a).book false)

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable abbrev job := R.table B.label B.slots B.edges
abbrev Idx (a : Fin D.jobs.length) := Fin (B.job a).free
abbrev Entry (a : Fin D.jobs.length) :=
  BulkDemand (B.cell a) (B.sparse.ground B.bank.roster B.reach) B.status B.tape
abbrev Field (α : Type) := (a : Fin D.jobs.length)→B.Idx a→α

noncomputable def total (i : Fin g) (f : B.Field Rat) : Rat :=
  ((D.atGuest i).map fun a => ((List.finRange _).map (f a)).sum).sum

noncomputable def volume (i : Fin g) (f : B.Field Nat) : Nat :=
  ((D.atGuest i).map fun a => ((List.finRange _).map (f a)).sum).sum

theorem price (i : Fin g) (f : B.Field Nat) (c : Rat) :
    B.total i (fun a x => c*(f a x:Rat))=c*(B.volume i f:Rat) := by
  unfold total volume
  simp only [rat_sum_map_scale,PinColor.cast_sum_nat,List.map_map,Function.comp_def]

theorem add (i : Fin g) (f g : B.Field Rat) :
    B.total i (fun a x => f a x+g a x)=B.total i f+B.total i g := by
  simp only [total,rat_sum_map_add]

theorem sub (i : Fin g) (f g : B.Field Rat) :
    B.total i (fun a x => f a x-g a x)=B.total i f-B.total i g := by
  simp only [total,rat_sum_map_sub]

theorem scalar (i : Fin g) (c : Rat) (f : B.Field Rat) :
    B.total i (fun a x => c*f a x)=c*B.total i f := by
  simp only [total,rat_sum_map_scale]

theorem deviation (f p l : B.Field Rat) (pos : B.Field Prop)
    (h : ∀ a∈D.atGuest i,∀ x, BulkDeviation (f a x) (p a x) (l a x) (pos a x)) :
    BulkDeviation (B.total i f) (B.total i p) (B.total i l) (∀ a∈D.atGuest i,∀ x,pos a x) := by
  unfold total
  apply (BulkDeviation.sum _ _ _ _ (fun a => ∀ x∈List.finRange _,pos a x)
    (fun a ha => BulkDeviation.sum _ (f a) (p a) (l a) _ (fun x _ => h a ha x))).weaken
    Rat.le_refl Rat.le_refl
  exact fun ok a ha x _ => ok a ha x

theorem volume_cap (cost : D.Costed w N limit) (within : (F i).order≤N)
    (f : B.Field Nat) (bound : ∀ a x,f a x≤(B.job a).siteWeight x) :
    B.volume i f≤3*N :=
  Nat.le_trans (DegreeLedger.sum_map_le _ _ _ fun a _ =>
    DegreeLedger.sum_map_le _ (f a) _ (fun x _ => bound a x))
    (R.total_within B.label B.slots B.edges cost i within)

theorem here {a} (m : a∈D.atGuest i) : (B.job a).guest=i :=
  (mem_vertices (P:=D.here i)).mp m

theorem start_eq (a) (h : 0<(B.job a).fixed) :
    ∃ x, R.port (D.job a).1 .primary a=[x] ∧
      (B.cell a).root.start (B.cell a).trials.order_pos=B.label (D.job a).1 x := by
  let t : Fin (D.job a).2.fixed.length := ⟨_,(R.origin a).index h⟩
  let x := (D.job a).2.fixed.get t
  have mem : x∈R.port (D.job a).1 .primary a := (R.primary_get a t).mpr rfl
  have len := R.primary_small (D.job a).1 a
  refine ⟨x,?_,?_⟩
  · have len1 := List.length_pos_of_mem mem
    obtain ⟨y,e⟩ := List.length_eq_one_iff.mp (show (R.port (D.job a).1 .primary a).length=1 by omega)
    rw [e] at mem ⊢
    rw [List.mem_singleton.mp mem]
  · rw [B.shape,RootedBulk.start,dite_eq_left h]
    rfl

theorem primary_total (cost : D.Costed w N limit) (i : Fin g)
    (f : (a : Fin D.jobs.length)→B.Idx a→Fin v→Rat)
    (bare : ∀ a,¬0<(B.job a).fixed→∀x u, f a x u=0) :
    ((D i).anchors.map fun z =>
      R.sitePost B.label B.slots B.edges i .primary [] (fun a x _ => f a x) z (B.label i z)).sum =
    B.total i (fun a x => f a x ((B.cell a).root.start (B.cell a).trials.order_pos)) := by
  rw [R.sitePost_actual _ _ _ cost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  rw [R.roster_here]
  have gi : (D.job a).1=i := B.here m
  subst i
  by_cases attached : 0<(B.job a).fixed
  · obtain ⟨x,h,p⟩ := B.start_eq a attached
    rw [h,List.map_singleton,List.sum_singleton,←p]
  simp only [bare a attached,rat_sum_const,Rat.mul_zero]

end BulkBoard
end BHPT.AtomPrep.PinMerge
