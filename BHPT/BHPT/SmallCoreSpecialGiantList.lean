module
public import BHPT.SmallCoreSpecialCrowns

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout

theorem group_flat_perm {L : List α} (f g : α→List β)
    (eq : ∀ a∈L,(f a).Perm (g a)) : (L.flatMap f).Perm (L.flatMap g) := by
  induction L with
  | nil => exact .rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (eq _ List.mem_cons_self).append (ih (fun _ h => eq _ (List.mem_cons_of_mem _ h)))

end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Regular.Layout.NativeLowPhases
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice HighPivotPlacement SlotJoin Assisted
variable {F : Family g} {n spare I T e : Nat} {U : RawLedger F n spare (n/(2*I)) T (gap e)}
variable {D : List (Fin U.count)} {G : Family (m+1)} {R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  {Z : Layout G (sort_family U.regular) D n R δ β p qual}
  {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
  {C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice}
  {H : Graph (m+1+p)} {B : PhysicalOrdinaryInput U H}
  {cut giantThreshold ordinaryThreshold : Nat} {E : List (Edge (m+1+p))}
  {zone : List (Fin (m+1+p))}
  (A : Z.NativeLowPhases C B cut giantThreshold ordinaryThreshold E zone)

variable (r : Fin U.count) (cut0 : 1≤cut) (ss : spare≤n)

noncomputable def giantCrowns : List (Z.Crown spare) :=
  A.giants.settled.history.attach.map (fun t => A.giantCrown t.val t.property r cut0 ss)

theorem giantCrowns_names :
    (A.giantCrowns r cut0 ss).map Crown.guest=U.giantNames := by
  rw [giantCrowns,List.map_map]
  change A.giants.settled.history.attach.map (fun t => U.allocatorOrigin r t.val.1)=_
  rw [List.attach_map_val (f:=fun t : A.TrialRow => U.allocatorOrigin r t.1)]
  rw [show A.giants.settled.history.map (fun t => U.allocatorOrigin r t.1)=
        (A.giants.settled.history.map (fun t => t.1)).map (U.allocatorOrigin r)
        from List.map_map.symm,A.giants.settled.keys,RawLedger.giantTags,List.map_map]
  simp only [Function.comp_def,U.allocatorOrigin_slot]
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem giantCrowns_stock (small : 10*spare≤n) :
    ∀ c∈A.giantCrowns r cut0 ss,c.rich ∧ (∀ y∈c.group.tails,y=c.center) := by
  intro c cm
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp cm
  refine ⟨A.giantCrown_rich _ t.property r cut0 ss small,?_⟩
  intro y ym
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ym
  exact (A.giant_root_eq _ t.property).trans (A.key_bin _ t.property r)

theorem giantCrowns_pairwise :
    (A.giantCrowns r cut0 ss).Pairwise Crown.Compatible := by
  have base := A.giants.settled.sameBinDisjoint
  have pulled : A.giants.settled.history.attach.Pairwise (fun a b =>
        A.giants.high.bin a.val.1=A.giants.high.bin b.val.1 →
          ∀ x∈a.val.2.labels,x∉b.val.2.labels) := by
    have h := List.pairwise_map.mp (show
      (A.giants.settled.history.attach.map Subtype.val).Pairwise
      (fun a b => A.giants.high.bin a.1=A.giants.high.bin b.1 →
        ∀ x∈a.2.labels,x∉b.2.labels) by rwa [List.attach_map_subtype_val])
    exact h
  apply List.pairwise_map.mpr
  apply pulled.imp
  intro a b h eq x xm
  change x∈((A.giantCrown _ a.property r cut0 ss).group.poses.filter
      (fun y => decide (y∈Z.regLabels))) at xm
  have h₁ : (A.giantCrown _ a.property r cut0 ss).bans=a.val.2.labels :=
    A.giant_bans _ a.property cut0
  have h₂ : (A.giantCrown _ b.property r cut0 ss).bans=b.val.2.labels :=
    A.giant_bans _ b.property cut0
  change x∈(A.giantCrown _ a.property r cut0 ss).bans at xm
  change x∉(A.giantCrown _ b.property r cut0 ss).bans
  rw [h₁] at xm
  rw [h₂]
  exact h ((A.key_bin _ a.property r).trans (eq.trans (A.key_bin _ b.property r).symm)) x xm

theorem giantCrowns_paid :
    (A.specialBase.map Subtype.val).Perm
      ((E++(A.giantCrowns r cut0 ss).flatMap (fun c => c.group.old)).map Subtype.val) := by
  let H := A.giants.settled.history
  let before (t : A.TrialRow) := Z.fixedSeedBill A.giants.high giantSeedDefault t.1
  let next (t : A.TrialRow) := t.2.paid
  have se : Z.giantSeedDebits A.giants.high giantSeedDefault U.giantTags=H.flatMap before := by
    rw [giantSeedDebits,←A.giants.settled.keys,List.flatMap_map]
  rw [specialBase,se,List.append_assoc,List.map_append,List.map_append,List.map_append]
  apply List.Perm.append_left
  rw [←List.map_append]
  apply List.Perm.trans ((flatMap_two H before next).symm.map _)
  unfold giantCrowns
  rw [List.flatMap_map]
  have e : H.flatMap (fun i => before i++next i)=H.attach.flatMap
      (fun t => before t.val++next t.val) := by
    rw [←List.flatMap_map Subtype.val (fun i => before i++next i),List.attach_map_subtype_val]
  rw [e,List.map_flatMap,List.map_flatMap]
  apply group_flat_perm
  exact fun a _ => A.giantCrown_bill _ a.property r cut0 ss

end BHPT.SmallCore.Regular.Layout.NativeLowPhases
