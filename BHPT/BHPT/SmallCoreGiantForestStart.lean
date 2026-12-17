module
public import BHPT.SmallCoreGiantForestRun

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable {J : Family k}
  (fixed low : (i : Fin k) → List (Fin (J i).order))
  (start : (i : Fin k) → PartialEmbedding (J i).graph (Edge.graphComplete (m+1+p)) (fixed i))
  (base : List (Edge (m+1+p))) (threshold cut : Nat)

theorem no_base_regular_contact
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    {x y : Fin (m+1+p)} (xr : x∈Z.regLabels) :
    Orientation.name (x,y)∉base.map Subtype.val := by
  obtain ⟨i,_,u,xu⟩ := Z.block_labels_mem.mp xr
  intro paid
  obtain ⟨e,em,en⟩ := List.mem_map.mp paid
  have same : Orientation.name (Edge.low e,Edge.high e)=Orientation.name (x,y) := by
    change (if e.val.1.val≤e.val.2.val then e.val else e.val.swap)=_
    rw [ite_eq_left (Nat.le_of_lt e.property)]
    exact en
  rcases Leaf.sorted_name_inj same with ⟨a,_⟩|⟨_,b⟩
  · exact Z.reg_addr_fringe i u ((a.trans xu.symm) ▸ (baseFringe _ em).1)
  · exact Z.reg_addr_fringe i u ((b.trans xu.symm) ▸ (baseFringe _ em).2)

def GiantForestState.initial (bin : Fin k→Fin (m+1+p)) (P : List (Fin (m+1+p))) (baseND : base.Nodup)
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels) :
    Z.GiantForestState C fixed low start base threshold cut bin P [] := by
  have nD : (Z.giantPaid C fixed low start base []).Nodup := by simpa [giantPaid] using baseND
  refine ⟨[],rfl,(fun _ no => False.elim (List.not_mem_nil no)),List.Pairwise.nil,nD,?_,?_,?_⟩
  · intro i j u v pay
    exact False.elim (Z.no_base_regular_contact base baseFringe
      (Z.block_labels_mem.mpr ⟨i,List.mem_finRange _,u,rfl⟩) (by simpa [giantPaid] using pay))
  · intro x
    change 0≤threshold+cut
    omega
  · intro x _
    have empty : (Z.priorSafeDamage C base baseND).edges=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e em
      obtain ⟨orig,safe⟩ := List.mem_filter.mp em
      have adj : (Z.safeHost (Z.selectedPair C)).Adj (Edge.low e) (Edge.high e) :=
        ⟨e,of_decide_eq_true safe,.inl ⟨rfl,rfl⟩⟩
      obtain ⟨a,_,u,_,eq,_,_⟩ := Z.safe_host_sound (fun _ _ => pair_symm _ C) adj
      exact Z.reg_addr_fringe a u (eq ▸ (baseFringe e orig).1)
    have e : (Z.priorSafeDamage C (Z.giantPaid C fixed low start base []) nD).edges=[] := by
      simpa only [giantPaid,List.flatMap_nil,List.append_nil] using empty
    simp [Graph.degree,e,giantCharges,forestLoad,mass]

end BHPT.SmallCore.Regular.Layout
