module
public import BHPT.AtomDecompSsplit

@[expose] public section

/-! Conditional on the chosen labels only through an explicit equality
at earlier IDs. The two old sums use the actual fixed scaffold payment
and actual hub injection, respectively. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

noncomputable def pinPaid (b : ChargeRow F) (Y : List (Fin v)) :=
  (A.hub.attach.map fun h => Series fun j =>
    A.pinRow b h j*(if (O.assigned h j).tip∈Y then 1 else 0)).sum

def oldPaid (b : ChargeRow F) (Y : List (Fin v)) :=
  (D.nonhubSites.map (fun s => if A.label s.1 s.2∈Y then sitePrice b s else 0)).sum

def newPaid (D : AtomDecomposition F K) (b : ChargeRow F)
    (f : (i : Fin g)→Fin (F i).order→Fin v) (Y : List (Fin v)) :=
  (D.chronNew.map fun s => if f s.1 s.2∈Y then sitePrice b s else 0).sum

def extendsOld (f : (i : Fin g)→Fin (F i).order→Fin v) :=
  ∀ i,∀ x∈(D i).old,f i x=A.oldLabel O i x

variable {f : (i : Fin g)→Fin (F i).order→Fin v}

theorem measured_pin (keep : A.extendsOld O f) (b : ChargeRow F) (Y : List (Fin v)) :
    A.hubSum (onSet b f Y)=A.pinPaid O b Y := by
  rw [hubSum,pinPaid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  rw [Orientation.series_map,Orientation.series_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have k := keep _ _ (List.mem_append_right _ (A.pin_site_original h j))
  rw [A.pin_site_label O h j] at k
  unfold pinRow sitePrice onSet
  rw [k]
  split <;> simp

theorem measured_old (keep : A.extendsOld O f) (b : ChargeRow F) (Y : List (Fin v)) :
    (D.nonhubSites.map (sitePrice (onSet b f Y))).sum=A.oldPaid b Y := by
  unfold oldPaid
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,a⟩ h
  have m := (List.mem_filter.mp (D.nonhub_sites_mem.mp h)).1
  have t := keep i a (List.mem_append_left _ m)
  rw [A.label_keeps_scaffold O m] at t
  simp only [sitePrice,onSet,t]

theorem measured_split (keep : A.extendsOld O f) {b} (z : D.offHubs b) (Y : List (Fin v)) :
    D.mass (onSet b f Y)=A.oldPaid b Y+A.pinPaid O b Y+newPaid D b f Y := by
  have h : D.offHubs (onSet b f Y) := fun i a m => by simp [onSet,z i a m]
  rw [A.sources_split h,A.measured_pin O keep,A.measured_old O keep]
  rfl

end BHPT.AtomPrep.AtomDecomposition.Scaffold
