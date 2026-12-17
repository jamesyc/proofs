module
public import BHPT.PathChestDRows

@[expose] public section

/-! Produce both D forecasts from original joint counts and two
pointwise rates, without treating the independent-looking product
of letters as independence of events. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble NativeSplit Wire Engine

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {D : DBook I L G j q}

theorem DFactor_unit {ρ κ : Rat} (ru : 0≤ρ ∧ ρ≤1) (ku : 0≤κ ∧ κ≤1)
    (x : Literal b j) : 0≤DFactor ρ κ x ∧ DFactor ρ κ x≤1 := by
  cases x with
  | side _ | cross _ _ => exact ru
  | mask _ _ => exact ku
  | task _ => exact ⟨show (0:Rat)≤1 by decide,Rat.le_refl⟩

theorem DFactor_exact {ρ κ c d : Rat} {before after : Role→Rat}
    (endpoints : ρ*c=d)
    (eq : ∀ a,rowFactor κ a*before a=after a)
    (du : 0≤d ∧ d≤1) (u : ∀ a,0≤after a ∧ after a≤1) :
    Variation (fun x : Literal b j => DFactor ρ κ x * StageG.rate (fun _ => c) c before x)
      (StageG.rate (fun _ => d) d after) 0 := by
  have p : (fun x : Literal b j => DFactor ρ κ x * StageG.rate (fun _ => c) c before x) =
      StageG.rate (fun _ => d) d after := by
    funext x
    cases x with
    | side _ | cross _ _ => exact endpoints
    | mask _ a => cases a; exact eq .x; exact eq .y
    | task _ => exact eq .z
  rw [p]
  have unit (x : Literal b j) : 0≤StageG.rate (fun _ => d) d after x ∧
      StageG.rate (fun _ => d) d after x≤1 := by
    cases x with
    | side _ | cross _ _ => exact du
    | mask _ a => cases a; exact u .x;exact u .y
    | task _ => exact u .z
  exact ⟨unit,unit,fun _ => Near.refl _⟩

variable {Δ ρ κ e : Rat} (M : MenuPlan D.roster.templates 8 18 Δ)
    (visible : DVisible D (remain M.T M.w) ρ κ e)

include M visible in
theorem DVisible.forecast {c d a r z u : Rat} {before after : Role→Rat}
    (hb : 0<b) (ru : 0≤ρ ∧ ρ≤1) (ku : 0≤κ ∧ κ≤1)
    (du : 0≤d ∧ d≤1) (unit : ∀ h,0≤after h ∧ after h≤1)
    (endpoints : ρ*c=d) (eq : ∀ h,rowFactor κ h*before h=after h)
    (e0 : 0≤e) (a0 : 0≤a) (r0 : 0≤r)
    (start : tracks L G D.pending (freeWalls D) (StageG.rate (fun _ => c) c before) a)
    (rows : actualRows L D.pending (freeWalls D) before r)
    (edge : (b:Rat)*(8*e)+a≤z-Δ*(hostOrder b:Rat))
    (slot : (j:Rat)*(4*e)+r≤u-Δ*(hostOrder b:Rat)) :
    DForecast D (remain M.T M.w) (StageG.rate (fun _ => d) d after) after z u Δ :=
  ⟨panel_target_bound D.roster.templates start (DFactor_unit ru ku)
    (DVisible.wire M visible e0) (DFactor_exact endpoints eq du unit)
    a0 e0 Rat.le_refl hb (by rw [Rat.mul_zero,Rat.add_zero];exact edge),
   DVisible.rows M visible rows ku eq e0 r0 slot⟩

include M visible in
theorem DVisible.band {α β : Rat} (a0 : 0≤α) (b0 : 0≤β)
    (lo : α+e≤ρ) (hi : ρ+e≤β) : RateBand G (remain M.T M.w) α β := by
  refine ⟨a0,b0,?_⟩
  intro x hx
  obtain ⟨l,r⟩ := visible.edges x hx
  exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.StageG
