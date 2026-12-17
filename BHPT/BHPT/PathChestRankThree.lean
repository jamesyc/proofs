module
public import BHPT.PathChestSiteMarginal

@[expose] public section

/-! All four projections give actual capacities; all pairs of
sites get the inverse cubic logarithmic codegree bound required
by the finite matching routine. -/
namespace BHPT.PathCase.Engine.Round
open Nibble Linear Vacancy
variable {b k t R : Nat} {v : Data b} {U : Pages b} {W : Volume b} {IO OI : Sheets b}

theorem offset_nonnegative {α β : Type} {X : List α} {Y : List β} {G : α → β → Bool}
    {r : α → Rat} {c : β → Rat} {ρ e : Rat} {H : α → β → Rat}
    (s : Offset X Y G r c ρ e H) (h : e < ρ) {x y} (hx : x ∈ X) (hy : y ∈ Y) :
    0 ≤ H x y := by
  by_cases g : G x y
  · have p := (s.band x hx y hy).lo
    simp only [g,Coins.indicator,ite_true,Rat.mul_one] at p
    grind
  rw [s.legal x hx y hy g];exact Rat.le_refl

theorem panel_cap (s : Split v) (a : Panel v k t IO OI U W)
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

def congestion (k : Nat) : Rat := 2*((orderDensity k:Rat)+1)

theorem congestion_pos (k : Nat) : 0 ≤ congestion k := by
  have q : 0 ≤ (orderDensity k : Rat) := Rat.natCast_nonneg
  unfold congestion;grind

theorem panel_pair (s : Split v) (a : Panel v k t IO OI U W)
    (big : precision k R ≤ t) (above : 65536 ≤ (v.I ++ v.O).length) :
    let L := sheet s a.density
    ∀ x y, pairMass (List.finRange L.bids) (addressIncidence (initial L.net))
      L.price x y ≤ congestion k/((v.I ++ v.O).length.log2:Rat)^3 := by
  let L := sheet s a.density
  refine L.pairs (congestion_pos k) ?_ above
  have h : 2*levelFee k t < 1 := stable big
  have v0 : 0 ≤ (orderDensity k : Rat) := Rat.natCast_nonneg
  exact sheet_size s a.density (H:=(orderDensity k:Rat)+1) (by grind) (by grind)

theorem panel_rows (s : Split v) (a : Panel v k t IO OI U W) :
    let L := sheet s a.density
    ∀ x, rowStock (initial L.net) x L.price ≤ 1 :=
  (sheet s a.density).bounded (panel_cap s a)

end BHPT.PathCase.Engine.Round
