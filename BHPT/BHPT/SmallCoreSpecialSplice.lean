module
public import BHPT.SmallCoreSpecialDebits

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev hostGraph (_ : Layout G F D n R δ β p qual) : Graph (m+1+p) := Edge.graphComplete _

/-- Decode only those actual complete-host edges whose name was obtained
by the genuine internal original guest payments. -/
noncomputable def internalDebits : List (Edge (m+1+p)) :=
  Z.hostGraph.edges.filter (fun e => decide (e.val∈Z.internalNames))

theorem internal_debits_nodup : Z.internalDebits.Nodup := (Z.hostGraph.nodup).filter _
theorem internal_debits_sub : Z.internalDebits⊆Z.hostGraph.edges :=
  fun _ h => (List.mem_filter.mp h).1

theorem hit_internal_name {x y : Host (m:=m) (p:=p)}
    (hit : Orientation.name (x,y)∈Z.internalDebits.map Subtype.val) :
    Orientation.name (x,y)∈Z.internalNames := by
  obtain ⟨e,em,eq⟩ := List.mem_map.mp hit
  exact eq ▸ of_decide_eq_true (List.mem_filter.mp em).2

theorem EarlyRun.high_high_free {E}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x y : Host (m:=m) (p:=p)} (a : x∈Z.highDonor₀) (b : y∈Z.highDonor₁) :
    (debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y := by
  apply debit_adj_of_fresh_name
  · intro eq
    exact Z.high_donors_apart x a (eq.symm ▸ b)
  · rw [List.map_append,List.mem_append]
    exact fun h => h.elim (fun old => Z.high_cross_fresh a b (Z.hit_internal_name old))
      (fun new => EarlyRun.no_high Z run (List.mem_append_left _ a) new)

theorem EarlyRun.pivot_high_free {E}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x : Fin (m+1)} (a : x∈excluded F m D) {y : Host (m:=m) (p:=p)} (b : y∈Z.highLabels) :
    (debitForest Z.hostGraph (Z.internalDebits++E)).Adj (activeHost p x) y := by
  apply debit_adj_of_fresh_name
  · intro eq
    exact Z.excluded_outside_high_donors a (eq.symm ▸ b)
  · rw [List.map_append,List.mem_append]
    intro hit
    rcases hit with old|new
    · exact Z.pivot_contact_fresh a y (Z.hit_internal_name old)
    · apply EarlyRun.no_high Z run b
      exact (Orientation.name_swap (activeHost p x,y)).symm ▸ new

/-- Physical roster of the heads *actually* debited at a primary by the
early stages. To use the paper's primary-charge inequality, the chosen
full secondary-site roster may be larger than this list. -/
noncomputable def earlyHeads (E : List (Edge (m+1+p))) (x : Fin (m+1)) :
    List (Host (m:=m) (p:=p)) :=
  Z.donorLabels.filter (fun y => decide (Orientation.name (activeHost p x,y)∈E.map Subtype.val))

theorem early_heads_sub (E : List (Edge (m+1+p))) (x : Fin (m+1)) :
    Z.earlyHeads E x⊆Z.donorLabels := fun _ h => (List.mem_filter.mp h).1

theorem EarlyRun.exact_early_heads {E}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x : Fin (m+1)} (a : x∈excluded F m D) (y : Host (m:=m) (p:=p)) :
    Orientation.name (activeHost p x,y)∈(Z.internalDebits++E).map Subtype.val ↔
      y∈Z.earlyHeads E x := by
  rw [List.map_append,List.mem_append]
  constructor
  · intro tm
    have deb := tm.resolve_left (fun hs => Z.pivot_contact_fresh a y (Z.hit_internal_name hs))
    have hy := EarlyRun.primary_donor Z run (List.mem_map.mpr ⟨x,a,rfl⟩) deb
    exact List.mem_filter.mpr ⟨hy,decide_eq_true deb⟩
  · intro hy
    exact .inr (of_decide_eq_true (List.mem_filter.mp hy).2)

theorem EarlyRun.cut_remaining {E}
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    {x : Fin (m+1)} (a : x∈excluded F m D) {y : Host (m:=m) (p:=p)}
    (ne : activeHost p x≠y) (hy : y∉Z.earlyHeads E x) :
    (debitForest Z.hostGraph (Z.internalDebits++E)).Adj (activeHost p x) y :=
  debit_adj_of_fresh_name _ ne (fun hit => hy ((EarlyRun.exact_early_heads Z run a y).mp hit))

end BHPT.SmallCore.Regular.Layout
