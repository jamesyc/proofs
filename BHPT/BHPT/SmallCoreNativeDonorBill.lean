module
public import BHPT.SmallCoreNativeDonorInside
public import BHPT.SmallCoreNativeDonorCapacity

@[expose] public section

/-! Expand all donor settlements back to the exact sorted input names.
In the far case the merged trees are split, in the near case we return
only the first roster and keep its extras separate. -/
namespace BHPT.SmallCore.Regular
open SafePairs SafePairs.Native MultiLeaf SampleFactorial.Tickets BlockEligibility Assisted
namespace Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

variable (r : RosterSource F G)

def specialRoster := (excluded F m D++Z.roster.debris).flatMap r.bin++r.extras

def donorRoster := Z.chosen.donors.flatten.flatMap r.bin

theorem special_donor_split :
    (Z.donorRoster r++Z.specialRoster r).Perm (Z.remaining r) := by
  unfold donorRoster specialRoster remaining activeFringe
  simp only [List.flatMap_append,List.append_assoc]
  exact List.perm_append_comm_assoc _ _ _

theorem special_donor_unique : (Z.donorRoster r++Z.specialRoster r).Nodup :=
  (Z.special_donor_split r).nodup_iff.mpr
    (List.nodup_append.mp ((Z.remaining_split r).nodup_iff.mpr (List.nodup_finRange _))).1

theorem flatMap_two (L : List α) (a b : α→List γ) :
    (L.flatMap (fun i => a i++b i)).Perm (L.flatMap a++L.flatMap b) := by
  induction L with
  | nil => simp
  | cons x t ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    exact ((ih.append_left (b x)).trans (List.perm_append_comm_assoc _ _ _)).append_left (a x)

noncomputable def donorPanelPay (A : ∀ i,Z.DonorPanel i) :=
  (List.finRange Z.chosen.donors.length).flatMap (fun i => (A i).bill.spent)

variable {E : List (Edge (m+1+p))} {Rheads : List (Fin (m+1+p))}

theorem donor_bill (A : ∀ i,Z.DonorPanel i) (aLoc : ∀ i,(A i).loc=Z.donorLoc i)
    (L : ∀ i,Z.NativeDonorBill (E:=E) (Rheads:=Rheads) i (A i))
    (T : ∀ i,(A i).TerminalHeads)
    (names : ∀ i,((A i).terminalRows (T i)).map (receiptName (A i).globalFrames)=(L i).spent.map Subtype.val) :
    NamedRoster F (Z.donorRoster r)
      ((Z.fringeInternalDebits++Z.donorPanelPay A++
        (List.finRange Z.chosen.donors.length).flatMap (fun i => (L i).spent)).map Subtype.val) := by
  apply r.apply (List.nodup_append.mp (Z.special_donor_unique r)).1
  let is := List.finRange Z.chosen.donors.length
  let a := Z.donorInsideNames
  let b i := (A i).bill.spent.map Subtype.val
  let c i := (L i).spent.map Subtype.val
  have eq : is.flatMap Z.donorBlock=Z.chosen.donors.flatten := by
    rw [List.flatMap_def]
    have gen (X : List (List (Fin (m+1)))) : (List.finRange X.length).map X.get=X := by
      simpa only [List.finRange,List.map_ofFn,Function.comp_def] using
        (show List.ofFn X.get=X from List.ofFn_getElem)
    exact congrArg List.flatten (gen Z.chosen.donors)
  have nd : Z.chosen.donors.flatten.Nodup := by
    have h := Z.selected_flat_nd
    rw [selected,List.flatten_append] at h
    exact (List.nodup_append.mp h).1
  have localPay (i) : NamedRoster G (Z.donorBlock i) (a i++b i++c i) := by
    obtain ⟨f,_,pm⟩ := Panel.graft_terminal (T i)
    have inner : (((Edge.graphComplete (width n R)).edges.map Subtype.val).map (A i).liftName)=a i := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      change Orientation.name ((A i).loc.toFun _,(A i).loc.toFun _)=_
      rw [aLoc i]
      rfl
    rw [inner,names i] at pm
    exact (NamedRoster.of_block (Z.donorRow i).len (Z.local_nodup (Z.donor_mem i)) f).permute .rfl pm
  have full := NamedRoster.of_blocks Z.donorBlock
    (fun i => a i++b i++c i) (eq.symm ▸ nd : (is.flatMap Z.donorBlock).Nodup) (fun i _ => localPay i)
  refine full.permute (List.Perm.of_eq eq) ?_
  rw [List.map_append,List.map_append,donorPanelPay,List.map_flatMap,List.map_flatMap]
  exact (flatMap_two is (fun i => a i++b i) c).trans
    (((flatMap_two is a b).trans (Z.donor_inside_exact.append_right _)).append_right _)

end Layout
end BHPT.SmallCore.Regular
