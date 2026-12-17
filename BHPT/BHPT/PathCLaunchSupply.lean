module
public import BHPT.PathCLaunchFromSweep

@[expose] public section

/-! Check the J₀ free-pair census against the same physical
permutation used in C, then spend the measured row edits before
claiming enough pairs to launch D. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine ConditionalBanks
variable {b m j : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem eligible_observed
    {A : List V} {H G : Graph (hostOrder b)} {R : List (V→Bool)}
    {d ξ z F : Rat} {r s : Nat} {free : V→Bool}
    (panel : Panel A L H G R d ξ z r)
    (row : Supported A L.special H R d ξ s free F) :
    Near ((L.eligible free).length:Rat) (F*F*(b:Rat)) (radius r s ξ z) := by
  have h := rectangle panel row row (X:=[]) (Y:=[]) List.nodup_nil List.nodup_nil
    (by simp) (by simp) (by simp)
  have eq : poolLabel G free []=free := by funext x; simp [poolLabel]
  rw [eq] at h
  have ctr : counted L free free=((L.eligible free).length:Rat) := by
    unfold counted SideLayout.eligible
    rw [List.countP_eq_length_filter]
    rfl
  rw [ctr] at h
  simpa only [List.length_nil,Nat.add_zero,Arm.baseSize,Rat.pow_zero,Rat.one_mul] using h

theorem d_supply_from_draw (dOwner : Fin j→Fin m) (raw : Fin m→V→Bool)
    {A : List V} {R : List (V→Bool)} {d ξ z F : Rat} {r q : Nat}
    (caps : SweepCaps S L r)
    (size : A.length=2*b) (bn : 1≤b) (ξ0 : 0≤ξ) (density : 0≤d ∧ d≤1)
    (draw : Drawn A L I.residual R z)
    (closed : ∀ i x,¬(C i).cutInterior x→raw i (I.image i x)=false)
    (rows : ∀ i,raw (dOwner i)∈R ∧ Marginal A L.special I.residual d ξ (raw (dOwner i)) F)
    (left : (q:Rat)+radius (2*(2*r)) (11+6*r) ξ z≤F*F*(b:Rat)) :
    ∀ i,q≤(L.eligible (S.afterFree L raw (dOwner i))).length := by
  let panel := launch_panel S size bn ξ0 density draw caps.host
  intro i
  have row : Supported A L.special I.residual R d ξ (11+6*r) (S.afterFree L raw (dOwner i)) F :=
    ⟨_,(rows i).1,(rows i).2,Nat.le_trans (S.row_edits raw closed _) (by have := caps.interior (dOwner i); omega)⟩
  have h := (eligible_observed panel row).down
  apply Rat.natCast_le_natCast.mp
  grind only

end BHPT.PathCase.StageG.CPanel
