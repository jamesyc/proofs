module
public import BHPT.PathChestDVisible

@[expose] public section

/-! The pre-payment joint row words retain exactly one free-slot
factor for each ordinary mask letter, and no factor for a duty. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble NativeSplit Wire Engine

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {D : DBook I L G j q}

theorem rowFactor_unit {κ : Rat} (ku : 0≤κ ∧ κ≤1) (a : Role) :
    0≤rowFactor κ a ∧ rowFactor κ a≤1 := by
  cases a
  · exact ku
  · exact ku
  · exact ⟨show (0:Rat)≤1 by decide,Rat.le_refl⟩

theorem rowProduct_price {κ : Rat} {before after : Role→Rat}
    (eq : ∀ a,rowFactor κ a*before a=after a) (W : List (Site b)) :
    (W.map fun x => rowFactor κ x.1).prod * guestProduct j before W =
      guestProduct j after W := by
  unfold guestProduct
  rw [←Rat.mul_assoc]
  apply congrArg (· * (j:Rat))
  induction W with
  | nil => exact Rat.one_mul _
  | cons x W ih =>
    simp only [List.map_cons,List.prod_cons]
    rw [←ih,←eq x.1]
    grind only

variable {Δ ρ κ e : Rat} (M : MenuPlan D.roster.templates 8 18 Δ)
    (visible : DVisible D (remain M.T M.w) ρ κ e)

include M visible in
theorem DVisible.rows {before after : Role→Rat} {z u : Rat}
    (h : actualRows L D.pending (freeWalls D) before z)
    (ku : 0≤κ ∧ κ≤1) (eq : ∀ a,rowFactor κ a*before a=after a)
    (e0 : 0≤e) (z0 : 0≤z) (budget : (j:Rat)*(4*e)+z ≤ u-Δ*(hostOrder b:Rat)) :
    RowTarget D (remain M.T M.w) after u Δ := by
  intro W req
  let X := (List.finRange j).filter (fun i => W.all (rowTerm L D.pending (freeWalls D) i))
  let Z := W.map (rowWire D)
  let k := fun x : Site b => rowFactor κ x.1
  have one (i : Fin j) (mem : i∈X) :
      Near ((term Z i).map (remain M.T M.w)).prod (W.map k).prod (4*e) := by
    have inc := List.all_eq_true.mp (List.mem_filter.mp mem).2
    rw [readFactors]
    unfold Z
    rw [List.map_map]
    apply (panel_product _ e0 _).grow
    · simpa only [Rat.natCast_ofNat] using Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.mpr req.1) e0
    intro x hx
    have r := DVisible.column M visible e0 i x (inc x hx)
    exact ⟨r.1,rowFactor_unit ku _,r.2⟩
  have len : X.length ≤ j := Nat.le_trans (List.length_filter_le ..)
    (by rw [List.length_finRange];exact Nat.le_refl _)
  have score := dense_near X (fun i => ((term Z i).map (remain M.T M.w)).prod) one
    (Rat.natCast_le_natCast.mpr len) (Rat.mul_nonneg (by decide) e0)
  have bound := product_unit_interval W (f:=k) (fun x _ => rowFactor_unit ku _)
  have tr := (h W req).scale bound.1
  have pp := Rat.mul_le_mul_of_nonneg_right bound.2 z0
  rw [Rat.one_mul] at pp
  unfold k at tr
  rw [FStock.guestCount,List.countP_eq_length_filter,rowProduct_price eq] at tr
  unfold rowPanel BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  exact (score.combine (tr.grow pp)).grow budget

end BHPT.PathCase.StageG
