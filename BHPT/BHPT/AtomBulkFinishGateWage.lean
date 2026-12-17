module
public import BHPT.AtomBulkFinishGatePost

@[expose] public section

/-! # The fixed original price of every prescribed receiving host
The scale used at a post is one per actual job; the charge covers
every legal later crop and preserves disjoint ownership within the
original chamber. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

variable {U : AtomDecomposition F K}

include B in
theorem unit_allowance {a : Fin D.jobs.length} {i : Fin g}
    (m : a∈D.atGuest i) : 1≤D.allowance i a := by
  have h := R.free_pos B.label B.slots B.edges a
  have count := DegreeLedger.sum_map_le (List.finRange (B.job a).free) (fun _ => 1)
    (B.job a).siteWeight (fun x _ => Nat.le_add_right 1 _)
  rw [DegreeLedger.sum_map_const,Nat.one_mul,List.length_finRange] at count
  exact Nat.le_trans h (Nat.le_trans count (D.allowance_actual R B.label B.slots B.edges m))

theorem post_above (q : Fin D.jobs.length→Rat) (n : ∀a,0≤q a)
    (i : Fin g) (p : Fin (F i).order) :
    0≤priceAt R q i p := by
  rw [priceAt,R.post_at]
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro _ _
  split
  · exact n a
  exact Rat.le_refl

theorem post_tariff (H : D.Recrop U) (cost : D.Costed w v limit)
    (hops : List Hop) (q : Fin D.jobs.length→Rat)
    (h : ∀a,0≤q a ∧ q a≤B.amp) (i : Fin g) (z : Fin (F i).order) :
    Box (R.post i .primary hops (fun a _ => q a) z)
      ((U.fixedTest i hops z:Rat)*B.amp) := by
  have nn := Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant
  apply H.post_one cost R _ _ _ _ (fun _ => 1) (fun _ m => B.unit_allowance m) _ nn
  intro a _ _ _
  rw [Rat.natCast_ofNat,Rat.one_mul]
  obtain ⟨u,b⟩ := h a
  exact ⟨by grind,b⟩

theorem price_charges (H : D.Recrop U) (cost : D.Costed w v limit)
    (q : Fin D.jobs.length→Rat)
    (h : ∀a,0≤q a ∧ q a≤B.amp) (i : Fin g) (z : Fin (F i).order) :
    0≤priceAt R q i z ∧ priceAt R q i z≤((U.fixedTest i [] z:Rat)*B.amp) :=
  ⟨post_above q (fun a => (h a).1) _ _,(B.post_tariff H cost [] q h _ _).2⟩

theorem price_edge (H : D.Recrop U) (cost : D.Costed w v limit)
    (z y : Fin v) (i : Fin g) (x : Fin (F i).order) :
    0≤priceAt R (B.firstFare z y) i x ∧
      priceAt R (B.firstFare z y) i x≤((U.fixedTest i [] x:Rat)*B.amp) :=
  B.price_charges H cost _ (B.fare_cap _ _) _ _

theorem price_incidence (H : D.Recrop U) (cost : D.Costed w v limit)
    (i : Fin g) (x : Fin (F i).order) :
    0≤priceAt R (fun _ => 1) i x ∧
      priceAt R (fun _ => 1) i x≤((U.fixedTest i [] x:Rat)*B.amp) :=
  B.price_charges H cost _ (fun _ => ⟨by decide,B.window.constant⟩) _ _

end BulkBoard
end BHPT.AtomPrep.PinMerge
