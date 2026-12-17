module
public import BHPT.SmallCoreGiantForestStart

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

def giantOriginalMass (J : Family k) (low : (i : Fin k)→List (Fin (J i).order)) (i : Fin k) :=
  mass (low i) (J i).graph.degree

private theorem giant_charges_mass :
    ∀ L : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start),
      mass (L.flatMap (fun r => r.2.charges)) Prod.snd=
        mass (L.map (fun r => r.1)) (giantOriginalMass J low) := by
  intro L
  induction L with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,show mass (r.2.charges++rs.flatMap (fun r => r.2.charges)) Prod.snd=
      mass r.2.charges Prod.snd+mass (rs.flatMap (fun r => r.2.charges)) Prod.snd from
        by simp only [mass,List.map_append,List.sum_append],ih,List.map_cons]
    change mass r.2.charges Prod.snd+_=giantOriginalMass J low r.1+_
    have eq : mass r.2.charges Prod.snd=giantOriginalMass J low r.1 := by
      simp only [GiantForestRow.charges,giantOriginalMass,forestCharges,mass,List.map_map,Function.comp_def]
    rw [eq]
    rfl

private theorem giant_bin_bound
    (bin : Fin k→Fin (m+1+p)) (i : Fin k) (cap : Nat)
    (L : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start))
    (small : ∀ j∈L.map (fun r => r.1),(low j).length≤cap)
    (few : ((L.map (fun r => r.1)).filter (fun j => decide (bin j=bin i))).length≤4) :
    (giantBinBlacklist bin i L).length≤4*cap := by
  let Y := L.filter (fun r => decide (bin r.1=bin i))
  have Ylen : Y.length≤4 := by
    rw [List.filter_map,List.length_map] at few
    exact few
  have bound := DegreeLedger.sum_map_le Y (fun r => r.2.labels.length) (fun _ => cap) (by
    intro r rm
    rw [GiantForestRow.labels,List.length_map]
    exact small _ (List.mem_map.mpr ⟨r,(List.mem_filter.mp rm).1,rfl⟩))
  change mass Y (fun r => r.2.labels.length)≤mass Y (fun _ => cap) at bound
  rw [mass_const] at bound
  change (Y.flatMap (fun r => r.2.labels)).length≤_
  rw [List.length_flatMap]
  rw [Nat.mul_comm cap Y.length] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_right cap Ylen)

set_option maxHeartbeats 1400000 in
/-- Run the entire giant roster. A single global original-degree mass
budget and one maximum same-bin occupancy replace all per-move room
assumptions. Every debit is still the graph actually installed. -/
theorem install_giant_family
    (all : List (Fin k)) (allND : all.Nodup)
    (bin : Fin k→Fin (m+1+p)) (P : List (Fin (m+1+p)))
    (root : (i : Fin k)→Fin (J i).order)
    (nd : ∀ i∈all,(low i++fixed i).Nodup)
    (seedFringe : ∀ i∈all,∀ v∈fixed i,(start i).image v∈Z.fringeLabels)
    (seedSep : ∀ i∈all,∀ j, j≠i → ∀ v∈fixed i,∀ u∈fixed j,
      (start i).image v=(start j).image u → bin j=bin i)
    (baseND : base.Nodup)
    (baseFringe : ∀ e∈base,Edge.low e∈Z.fringeLabels ∧ Edge.high e∈Z.fringeLabels)
    (size : ∀ i∈all,∀ v∈low i,(J i).graph.degree v≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (cap busyCap : Nat)
    (small : ∀ i∈all,(low i).length≤cap)
    (few : ∀ i∈all,(all.filter (fun j => decide (bin j=bin i))).length≤4)
    (massCap : mass all (giantOriginalMass J low)<threshold*(busyCap+1))
    (space : cap+P.length+4*cap+busyCap+(threshold+cut)≤n) :
    Nonempty (Z.GiantForestState C fixed low start base threshold cut bin P all) := by
  have go (todo done : List (Fin k)) (eq : done++todo=all)
      (S : Z.GiantForestState C fixed low start base threshold cut bin P done) :
      Nonempty (Z.GiantForestState C fixed low start base threshold cut bin P all) := by
    induction todo generalizing done with
    | nil =>
      rw [List.append_nil] at eq
      exact ⟨eq ▸ S⟩
    | cons i todo ih =>
      have iAll : i∈all := eq ▸ List.mem_append_right _ List.mem_cons_self
      have dAll : done⊆all := fun {_} h => eq ▸ List.mem_append_left _ h
      have unique := List.nodup_append.mp (eq.symm ▸ allND : (done++i::todo).Nodup)
      have fresh : i∉done := fun yes => unique.2.2 i yes i List.mem_cons_self rfl
      have dND := unique.1
      have ledgerMass := Z.giant_charges_mass C fixed low start S.history.reverse
      rw [List.map_reverse,S.keys] at ledgerMass
      have sumEq : mass (done.reverse) (giantOriginalMass J low)=mass done (giantOriginalMass J low) := by
        unfold mass
        exact (((List.reverse_perm done).map (giantOriginalMass J low)).sum_nat)
      rw [sumEq] at ledgerMass
      have full : mass done (giantOriginalMass J low)≤mass all (giantOriginalMass J low) := by
        rw [←eq]
        simp only [mass,List.map_append,List.sum_append]
        omega
      have busy := busyForest_count (Z.giantCharges C fixed low start S.history) threshold
      change threshold*(busyForest (Z.giantCharges C fixed low start S.history) threshold).length≤
        mass (S.history.reverse.flatMap (fun r => r.2.charges)) Prod.snd at busy
      rw [ledgerMass] at busy
      have busyOK : (busyForest (Z.giantCharges C fixed low start S.history) threshold).length≤busyCap := by
        by_cases yes : (busyForest (Z.giantCharges C fixed low start S.history) threshold).length≤busyCap
        · exact yes
        apply False.elim
        have le : busyCap+1≤(busyForest (Z.giantCharges C fixed low start S.history) threshold).length := by omega
        exact (Nat.not_le_of_gt massCap) (Nat.le_trans (Nat.mul_le_mul_left threshold le) (Nat.le_trans busy full))
      have fewActual : ((S.history.map (fun r => r.1)).filter (fun j => decide (bin j=bin i))).length≤4 := by
        rw [S.keys]
        have leftND : (done.filter (fun j => decide (bin j=bin i))).Nodup := dND.filter _
        exact Nat.le_trans (leftND.length_le_of_subset
          (fun {_} h => let z := List.mem_filter.mp h; List.mem_filter.mpr ⟨dAll z.1,z.2⟩)) (few i iAll)
      have blacklist := Z.giant_bin_bound C fixed low start bin i cap S.history
        (by rw [S.keys]; exact fun j jm => small j (dAll jm)) fewActual
      have iSmall := small i iAll
      have room : (low i).length+P.length+(giantBinBlacklist bin i S.history).length+
          (busyForest (Z.giantCharges C fixed low start S.history) threshold).length+(threshold+cut)≤n := by omega
      obtain ⟨Q⟩ := S.advance i fresh (root i) (nd i iAll) (seedFringe i iAll) (seedSep i iAll)
        (fun x xr _ _ => Z.no_base_regular_contact base baseFringe xr) (size i iAll) many host thin room
      exact ih (done++[i]) (by simpa only [List.append_assoc,List.singleton_append] using eq) Q
  exact go all [] rfl (GiantForestState.initial Z C fixed low start base threshold cut bin P baseND baseFringe)

end BHPT.SmallCore.Regular.Layout
