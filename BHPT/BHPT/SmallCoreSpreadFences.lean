module
public import BHPT.SmallCoreSpreadActive
public import BHPT.SmallCoreNativeDonorCuts

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

local notation "Ix" => (Fin (List.length (spreadLabels Z A)))
local notation "G₁" => (fun i : Ix => Z.exceptionalFamily (List.get Q i))


namespace ActiveSpread
variable {tips : List (Fin (m+1+p)×Nat)} (B₂ : ActiveSpread Z A S k tips)

noncomputable abbrev roster (i : Ix) :=
  liveIDs Z A S i++(List.finRange p).map (B₂.cut.guest i).leaf

theorem fences (i : Ix) :
    (B₂.cut.guest i).out.DonorCoreFence W ∧
    OriginalTipParents ((G₁) i) (B₂.roster Z A S i) :=
  (B₂.cut.guest i).source_fences W (fun j => (B₂.panel.tape Z A S).ownerLive i (physicalCopy B₂.layers i j))
    (B₂.panel.paidCenter_out Z A S B₂.layers i) (SpreadPanel.paidHead_out Z)
    ((B₂.panel.f i).donor_fence_of_core W (SpreadPanel.included Z A S i))
    (OriginalTipParents.of_core (SpreadPanel.included Z A S i))

theorem scope (i : Ix) (u) (um : u∈B₂.roster Z A S i) :
    (B₂.cut.guest i).out.image u∈(Z.exceptionPassive++A.U)++W := by
  rcases List.mem_append.mp um with a|a
  · rw [(B₂.cut.guest i).extendsOld u a]
    rcases List.mem_append.mp (B₂.panel.room Z A S i u a) with h|h
    · exact List.mem_append_left _ (List.mem_append_right _ (label_sub Z A.M .spread h))
    exact List.mem_append_right _ h
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp a
  rw [(B₂.cut.guest i).assigned]
  exact List.mem_append_left _ (List.mem_append_left _ (Z.cyclicHead_mem h))

theorem old_pay (i : Ix) :
    ((B₂.panel.f i).payment (fun _ => true)++(B₂.cut.guest i).paid).Perm
      ((B₂.cut.guest i).out.payment (fun _ => true)) := by
  have split := (B₂.cut.guest i).suffix_payment_exact
    (fun j => (B₂.panel.tape Z A S).ownerLive i (physicalCopy B₂.layers i j))
  apply List.Perm.trans (split.symm.append_left _)
  apply splice_payment _ _ (B₂.cut.guest i).extendsOld (List.subset_append_left _ _)
  refine List.nodup_append.mpr ⟨PartialEmbedding.payment_nodup ..,PartialEmbedding.payment_nodup ..,?_⟩
  intro e em y ym eq
  subst y
  have both := (B₂.exactCut e).mp (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,split.mem_iff.mp ym⟩)
  have old : e∈B₂.panel.coreDelta Z A S := by
    unfold SpreadPanel.coreDelta SpreadPanel.ordered
    rw [List.flatMap_map]
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,em⟩
  obtain ⟨⟨x,xm,xe⟩,y⟩ := both
  exact B₂.panel.coreFree Z A S e old ⟨⟨x,((Z.actual_spread_labels A x).mp xm).1,xe⟩,y⟩

theorem collect_bills {α β' : Type} (a b c : α→List β')
    (h : ∀ i,(a i++b i).Perm (c i)) (L : List α) :
    (L.flatMap a++L.flatMap b).Perm (L.flatMap c) := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_cons]
    apply List.Perm.trans _ ((h x).append ih)
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [←List.append_assoc,←List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem original_pay : B₂.after.Perm (A.last++(List.finRange d₀).flatMap
    (fun i => (B₂.cut.guest i).out.payment (fun _ => true))) := by
  apply B₂.pay.trans
  rw [List.append_assoc,SpreadPanel.coreDelta,SpreadPanel.ordered,List.flatMap_map]
  exact (collect_bills _ _ _ (B₂.old_pay Z A S) _).append_left _

end ActiveSpread
end BHPT.SmallCore.Regular.Layout
