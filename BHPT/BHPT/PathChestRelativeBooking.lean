module
public import BHPT.PathChestRelativePanel

@[expose] public section

/-! The matching price is unchanged by sharpening the subsequent
vacancy guarantee.  Capacity still comes from the exact projections.
Use the single sharp certificate instead of asking for a second
panel or matching. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear Vacancy
variable {b k t R : Nat} {v : Data b} {U : Pages b} {W : Volume b} {IO OI : Sheets b}
  {η : Rat} {K : Nat}

theorem relative_panel_cap (s : Split v) (a : Damped v k t IO OI U W)
    (c : Role) (x : Fin b) (hx : x ∈ v.I ++ v.O) (y : Fin b) (hy : y ∈ v.I ++ v.O) :
    load v U W c x y ≤ 1 := by
  have p : sideValue v.E c x y ≤ 1 := by
    unfold sideValue Coins.indicator
    split <;> decide
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
  · rw [full_ii hx hy];decide
  · rw [full_io s a.density c hx hy]
    have := offset_nonnegative (a.crossing.first c) a.lower hx hy
    grind
  · rw [full_oi s a.density c hx hy]
    have := offset_nonnegative (a.crossing.second c) a.lower hx hy
    grind
  · rwa [full_oo s a.density c hx hy]
theorem relative_panel_pair (s : Split v) (a : Damped v k t IO OI U W)
    (big : precision k R ≤ t) (above : 65536 ≤ (v.I ++ v.O).length) :
    let L := sheet s a.density
    ∀ x y, pairMass (List.finRange L.bids) (addressIncidence (initial L.net))
      L.price x y ≤ congestion k/((v.I ++ v.O).length.log2:Rat)^3 := by
  let L := sheet s a.density
  refine L.pairs (congestion_pos k) ?_ above
  have h : 2*levelFee k t < 1 := stable big
  have v0 : 0 ≤ (orderDensity k : Rat) := Rat.natCast_nonneg
  exact sheet_size s a.density (H:=(orderDensity k:Rat)+1) (by grind) (by grind)

theorem relative_panel_rows (s : Split v) (a : Damped v k t IO OI U W) :
    let L := sheet s a.density
    ∀ x, rowStock (initial L.net) x L.price ≤ 1 :=
  (sheet s a.density).bounded (relative_panel_cap s a)
theorem relative_native_round (s : Split v) (a : Damped v k t IO OI U W)
    (val : Valid v.E) (simple : v.E.Nodup) (bal : Balanced v.E)
    (big : precision k R ≤ t) (pos : 0 < η)
    (size : nativeCut k K η ≤ (v.I ++ v.O).length)
    (L : List (Check b)) (valid : ∀ q ∈ L, Clean (v.I ++ v.O) q)
    (number : L.length ≤ (v.I ++ v.O).length^K) :
    ∃ D, Partial v D ∧ ∀ q ∈ L,
      Small (η*mass (v.I ++ v.O)) (recorded D q - predicted (sheet s a.density) q) := by
  have height : 10 ≤ (v.I ++ v.O).length :=
    Nat.le_trans (by decide : 10 ≤ 65536) (Nat.le_trans (Nat.le_max_left ..) size)
  let B := sheet s a.density
  have c := register B (relative_panel_rows s a) L valid height number
  have sizes := Nat.max_le.mp size
  obtain ⟨S,_,r⟩ := fractional_matching_at_cutoff 3 1 (K+4) (by decide) 1 4 2
    (congestion k) η (by decide) (by decide) (by decide) (congestion_pos k) pos
    (v.I ++ v.O).length sizes.2 B.net B.price L (watch B) (fun q => ids (watch B q)) B.rank c.checks
    (fun i => Rat.le_of_lt (B.price_pos i)) (relative_panel_rows s a)
    (relative_panel_pair s a big sizes.1) c.length c.rows
  have P := leftover s a.density val simple bal S
  refine ⟨Book.chosen (B:=B) S,P,?_⟩
  intro q h
  have u := r q h
  rw [observe,predict] at u
  exact ⟨u.1,u.2⟩

end BHPT.PathCase.Engine.Round
