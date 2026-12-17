module
public import BHPT.PathChestEPanel

@[expose] public section

/-! Every surviving E probe is either a genuine physical pair,
a frozen J0 mask, or a frozen task. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Nibble Engine Wire NativeSplit

theorem MenuPlan.remain_upper {v g r d k : Nat} {Δ : Rat}
    {S : Fin r→AtomTemplate v g} (M : MenuPlan S d k Δ) (x : BulkSite v g r) :
    remain M.T M.w x ≤ 1 := by
  have z : 0 ≤ baseLoad M.T M.w x := by
    rw [←mean_retained]
    exact sum_nonneg _ _ (fun i _ => M.R.nonnegative i)
  unfold remain
  grind only

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

variable {L : SideLayout b} {j : Nat}
  {A : List (Fin j×Fin b)} {V : Fin j→List (Fin (hostOrder b))}
  {side : Bool→Rat} {cross : Rat} {δ : Role→Rat} {z : Rat}
  (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)
  (tr : tracks L G A V (StageG.rate side cross δ) z)
variable {Δ : Rat} (M : MenuPlan E.roster.templates 8 17 Δ)
  (legal : ∀ a∈M.T,E.roster.positionLegal a)
variable {η : Rat} (point : ∀ x k y,G.Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
    Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
      (signedFraction E x k) η)

include M point in
theorem spoke_visible (x : Fin (hostOrder b)) (y : Fin b → Fin (hostOrder b))
    (inj : ∀ {i k},y i = y k → i=k) (i : Fin b) (k : Bool)
    (h : AdjBit G x (y i)=true) (col : sideGood E.side x k (y i)=true) :
    (0≤value (remain M.T M.w) i (spoke m t x y inj) ∧
      value (remain M.T M.w) i (spoke m t x y inj)≤1) ∧
    Near (value (remain M.T M.w) i (spoke m t x y inj)) (signedFraction E x k) η := by
  have adj := (adjBit_true ..).mp h
  have ne := Graph.adj_ne adj
  simp only [value,spoke,line,dite_eq_left ne]
  exact ⟨⟨Rat.le_trans (Rat.le_of_lt M.τ0) (M.physical_survival _), M.remain_upper _⟩,
    point x k _ (G.adj_symm adj) col ne⟩

include sl sr M point in
theorem retention_visible (e0 : 0≤η) (i : Fin b) (x : Literal b j)
    (h : beforeBit L G A V x i=true) :
    (0≤observedRate L (fun _ => none) (remain M.T M.w) i x ∧
      observedRate L (fun _ => none) (remain M.T M.w) i x≤1) ∧
    Near (observedRate L (fun _ => none) (remain M.T M.w) i x) (bankRetention E x) η := by
  cases x with
  | side p =>
    have r := spoke_visible E M point (FStock.named L p.plus p.base) (FStock.named L p.plus)
      (FStock.embed L p.plus).injective i true h (by simp [sideGood,named_colour sl sr])
    rw [signedFraction,named_colour sl sr] at r
    exact r
  | cross x a =>
    cases a
    · exact spoke_visible E M point _ _ L.left.injective i false h (by simp [sideGood,sl,sr])
    · exact spoke_visible E M point _ _ L.right.injective i false h (by simp [sideGood,sl,sr])
  | mask _ _ | task _ =>
    exact ⟨⟨show (0:Rat)≤1 by decide,Rat.le_refl⟩,(Near.refl 1).grow e0⟩

include live sl sr tr M legal point in
theorem native_panel (z0 : 0≤z) (e0 : 0≤η) (hb : 1<b)
    (du : ∀ a,0≤δ a ∧ δ a≤1) (su : ∀ a,0≤side a ∧ side a≤1) (cu : 0≤cross ∧ cross≤1)
    {z' : Rat} (budget : (b:Rat)*(8*η)+z+8*(z+1) ≤ z'-Δ*(hostOrder b:Rat)) :
    PanelTarget E.roster.templates L (fun _ => none) G A V (remain M.T M.w)
      (plannedPrice E δ) z' Δ :=
  panel_target_bound E.roster.templates tr (keep_unit E M legal)
    (retention_visible E sl sr M point e0)
    (menu_variation E live sl sr tr M legal z0 hb du su cu)
    z0 e0 (by grind only) (by omega) budget

end BHPT.PathCase.StageG
