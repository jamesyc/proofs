module
public import BHPT.AtomDecompSrows

@[expose] public section

/-! Width and aggregate credit at every actual hub. The left-to-right
indices are the indices in the ordered injection, not children sorted
after observing their host labels. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)

noncomputable def pinRow (b : ChargeRow F) (h : A.HostHub) (j : Fin h.val.pins) :=
  sitePrice b (A.pinSite h j)

noncomputable def hubSum (b : ChargeRow F) :=
  (A.hub.attach.map (fun h => Series (A.pinRow b h))).sum

theorem pin_sum (b : ChargeRow F) :
    A.hubSum b = ((D.gatherSites (fun i => (D i).hubs.flatMap (D i).pins)).map
      (sitePrice b)).sum := by
  rw [←(A.original_pin_perm.map (sitePrice b)).sum_nat,pinSiteRoster,Tariff.nested]
  unfold hubSum
  simp only [List.map_map,Orientation.series_map]
  rfl

theorem sources_split {b} (h : D.offHubs b) :
    D.mass b=(D.nonhubSites.map (sitePrice b)).sum+
      A.hubSum b+(D.chronNew.map (sitePrice b)).sum := by
  rw [A.pin_sum]
  exact source_split h

theorem hub_guest (h : A.HostHub) :
    h.val.guest=(A.originalHub h).val.1 := by
  have q := A.hostHub_guest (A.originalHub h)
  rwa [A.original_hub_host] at q

theorem fibre_row (b : ChargeRow F) (h : A.HostHub) :
    Series (A.pinRow b h)≤((D (A.originalHub h).val.1).anchors.map
      (b (A.originalHub h).val.1)).sum := by
  rw [Orientation.series_map]
  apply Tariff.inject (List.nodup_finRange _) _ (A.pinOf h)
  · intro j _
    exact List.mem_append_left _ (A.pin_is_old (A.pin_of_mem h j))
  · intro j _ k _ e
    have same : A.pinSite h j=A.pinSite h k := congrArg (Sigma.mk _) e
    exact Fin.ext (A.pin_site_unique same).2
  · exact fun _ _ => Nat.le_refl _

theorem pin_width {b m} (c : D.Modest b m) (h : A.HostHub) : Series (A.pinRow b h)≤m :=
  Nat.le_trans (A.fibre_row b h) (c.row _)

theorem pin_total {b m} (c : D.Modest b m) : A.hubSum b≤g*m := by
  have n := mass_le c
  rw [A.sources_split c.none] at n
  omega

include A in
theorem ordinary_totals {b m} (c : D.Modest b m) :
    (D.nonhubSites.map (sitePrice b)).sum≤g*m ∧
    (D.chronNew.map (sitePrice b)).sum≤g*m := by
  have n := mass_le c
  rw [A.sources_split c.none] at n
  omega

end BHPT.AtomPrep.AtomDecomposition.Scaffold
