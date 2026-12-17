module
public import BHPT.AtomDecompSmeasured

@[expose] public section

/-! Earlier immutable debits at a set and, in particular, at a
single physical host. These identities do not mention an assignment
of any new anchor. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

theorem old_set {b} (z : D.offHubs b) (Y : List (Fin v)) :
    Series (fun i => ((D i).old.map fun a => if A.oldLabel O i a∈Y then b i a else 0).sum) =
    A.oldPaid b Y+A.pinPaid O b Y := by
  have eq := A.measured_split O (f:=A.oldLabel O) (fun _ _ _ => rfl) z Y
  have t : newPaid D b (A.oldLabel O) Y =
      Series (fun i => ((D i).newOrder.map (onSet b (A.oldLabel O) Y i)).sum) :=
    D.gathered (fun i => (D i).newOrder) (onSet b (A.oldLabel O) Y)
  rw [t,mass,Orientation.series_map,Orientation.series_map] at eq
  simp only [AnchorTopology.anchors,List.map_append,List.sum_append,Graph.sum_map_add] at eq
  rw [Orientation.series_map]
  exact Nat.add_right_cancel eq

theorem old_target {b} (z : D.offHubs b) (x : Fin v) :
    Series (fun i => ((D i).old.map fun a => if x=A.oldLabel O i a then b i a else 0).sum) =
    (D.nonhubSites.map fun a => if A.label a.1 a.2=x then sitePrice b a else 0).sum +
    (A.hub.attach.map fun h => Series fun j =>
      if (O.assigned h j).tip=x then A.pinRow b h j else 0).sum := by
  have t := A.old_set O z [x]
  have id (i a) : (if A.oldLabel O i a∈[x] then b i a else 0) =
      if x=A.oldLabel O i a then b i a else 0 := by simp [eq_comm]
  have h (q : A.HostHub) (j : Fin q.val.pins) :
      A.pinRow b q j * (if (O.assigned q j).tip∈[x] then 1 else 0) =
      if (O.assigned q j).tip=x then A.pinRow b q j else 0 := by
    by_cases e : (O.assigned q j).tip=x <;> simp [e]
  unfold oldPaid pinPaid at t
  simp only [id,h] at t
  simpa only [List.mem_singleton] using t

end BHPT.AtomPrep.AtomDecomposition.Scaffold
