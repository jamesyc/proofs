module
public import BHPT.SmallCoreRegularFringePanels

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- Case C §6 fringe-only ledger: the exceptional/passive, primary,
and donor rows together pay every edge of the fringe once. The
donor part is an exact request to the original reserve, not an
unspecified flow. Earlier sources and original primary embeddings
remain explicit inputs. -/
theorem complete_donor_fringe (q : Scale n R δ) (a : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    (Q : binQuota n F m D) (K : Fin (m+1)→List (Fin (m+1+p))) (Ksub : ∀ x,K x⊆Z.donorLabels)
    (E : List (Edge (m+1+p))) (early : E.Nodup)
    (oldOnly : ∀ x∈excluded F m D,∀ y∈Z.fringeLabels,
      Orientation.name (activeHost p x,y)∈E.map Subtype.val→y∈K x)
    (exDone : ∀ x∈Z.exceptionAndPassive,∀ y∈Z.exceptionAndPassive,x≠y→
      Orientation.name (x,y)∈E.map Subtype.val)
    (inside : ∀ i x y (ne : x≠y),
      Edge.ofDistinct ((Z.donorLoc i).toFun x) ((Z.donorLoc i).toFun y)
        (fun h => ne ((Z.donorLoc i).injective h))∈E) :
    ∃ A : ∀ i,Z.DonorPanel i,
      (∀ i,(A i).loc=Z.donorLoc i ∧ (A i).heads=Z.fringeLabels) ∧
      let core := E++Z.primaryFringeEdges Q K
      let added := (List.finRange Z.chosen.donors.length).flatMap (fun i => (A i).bill.spent)
      (core++added).Nodup ∧
      (∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
        Orientation.name (x,y)∈(core++added).map Subtype.val) ∧
      ∀ e∈added,e.low∈Z.fringeLabels ∧ e.high∈Z.fringeLabels := by
  let core := E++Z.primaryFringeEdges Q K
  have nd : core.Nodup := Z.primary_fringe_fresh Q E K Ksub early oldOnly
  have remain (e : Edge (m+1+p)) (er : e∈Z.fringeRemainder core) :
      e.low∈Z.donorLabels ∨ e.high∈Z.donorLabels := by
    have en := (Z.mem_fringeRemainder core e).mp er
    have not : Orientation.name (e.low,e.high)∉core.map Subtype.val := by
      intro hit
      obtain ⟨f,fm,fe⟩ := List.mem_map.mp hit
      have name : Orientation.name (e.low,e.high)=e.val := by
        unfold Orientation.name
        rw [ite_eq_left (show (e.low,e.high).1.val≤(e.low,e.high).2.val from Nat.le_of_lt e.property)]
        rfl
      exact en.2.2 ((Subtype.ext (fe.trans name)) ▸ fm)
    exact Z.fringe_tail_donor Q E K Ksub exDone e.low e.high en.1 en.2.1 e.low_ne_high not
  have avail := Z.donor_rows_available core
      (fun i x y ne => List.mem_append_left _ (inside i x y ne)) remain
  obtain ⟨A,rows,perm⟩ := Z.donor_pay_fringe avail q a thin cheap
  have joined := perm.append_left core
  refine ⟨A,rows,joined.nodup_iff.mpr (Z.fringe_remainder_fresh core nd),?_,?_⟩
  · intro x xf y yf ne
    exact (joined.map Subtype.val).mem_iff.mpr (Z.fringe_remainder_clique core x xf y yf ne)
  · intro e em
    exact ⟨((Z.mem_fringeRemainder core e).mp (perm.mem_iff.mp em)).1,
      ((Z.mem_fringeRemainder core e).mp (perm.mem_iff.mp em)).2.1⟩

end BHPT.SmallCore.Regular.Layout
