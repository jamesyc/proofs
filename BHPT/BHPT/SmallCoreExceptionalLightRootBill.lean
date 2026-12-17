module
public import BHPT.SmallCoreExceptionalLightMissPrice
public import BHPT.SmallCoreExceptionalLightSingleRun

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light
open Regular.Layout.SpreadMarch HeavyDateRoster
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}

theorem LightRun.paid_subset (L : Z.LightRun (jobs Z A cols) Q W I S U) :
    S.history⊆U.history := by
  induction L with
  | done => exact fun _ h=>h
  | step _ B rest ih =>
    exact fun _ h=>ih (B.paid.mem_iff.mpr (List.mem_append_left _ h))

noncomputable def LightRun.rootedBill :
    {I : List (Fin t)}→{S U : Z.LightWorld (t:=t)}→
    Z.LightRun (jobs Z A cols) Q W I S U→List (Fin (m+1+p)×Nat)
  | _,_,_,.done _ => []
  | _,_,_,.step (i:=i) _ B more =>
    let J := jobs Z A cols i
    prepay B.original.last.frame W (childFee _ J.root J.originalSelected)++LightRun.rootedBill more

noncomputable def lightOriginalCredits (A : Z.HeavyDateRoster trees)
    (cols : Fin 3→List (Fin (m+1+p))) (W : List (Fin (m+1+p))) (I : List (Fin t)) :
    List (Fin (m+1+p)×Nat) :=
  I.flatMap fun i=>let J := jobs Z A cols i; prepay J.seed W (childFee _ J.root J.originalSelected)

theorem LightRun.rooted_credit (L : Z.LightRun (jobs Z A cols) Q W I S U) (y) :
    forestLoad (L.rootedBill Z) y+forestLoad S.meter.selectedChildren y =
      forestLoad (Z.lightOriginalCredits A cols W I) y+forestLoad U.meter.selectedChildren y := by
  induction L with
  | done => rfl
  | @step i I S U qBan wBan C B rest ih =>
    let J := jobs Z A cols i
    let f := childFee (trees i) J.root J.originalSelected
    let current := prepay B.original.last.frame W f
    let before := prepay J.seed W f
    let extra := prepay (B.newOriginal Z) W f
    have names : J.fullLive.Perm (J.todo.map Prod.fst++J.old) := by
      change (J.todo.reverse.map Prod.fst++J.old).Perm _
      exact ((List.reverse_perm _).map _).append_right _
    have split := DonorMeters.prepay_original_append B.original.last.frame J.seed (B.newOriginal Z) W f
      names B.original.last.kept (fun _ _=>rfl)
    have eq : forestLoad current y=forestLoad extra y+forestLoad before y :=
      (DonorMeters.forestLoad_perm split y).trans (mass_append_exact _ _ _)
    have ih' : forestLoad (rest.rootedBill Z) y+
        (forestLoad extra y+forestLoad S.meter.selectedChildren y) =
          forestLoad (Z.lightOriginalCredits A cols W I) y+forestLoad U.meter.selectedChildren y := by
      change forestLoad (rest.rootedBill Z) y+forestLoad (extra++S.meter.selectedChildren) y=_ at ih
      rw [show forestLoad (extra++S.meter.selectedChildren) y=forestLoad extra y+forestLoad S.meter.selectedChildren y
        from mass_append_exact _ _ _] at ih
      exact ih
    change forestLoad (current++rest.rootedBill Z) y+forestLoad S.meter.selectedChildren y =
      forestLoad (before++Z.lightOriginalCredits A cols W I) y+forestLoad U.meter.selectedChildren y
    unfold forestLoad at ⊢
    rw [mass_append_exact,mass_append_exact]
    change forestLoad current y+forestLoad (rest.rootedBill Z) y+forestLoad S.meter.selectedChildren y =
      forestLoad before y+forestLoad (Z.lightOriginalCredits A cols W I) y+forestLoad U.meter.selectedChildren y
    omega

theorem LightRun.rooted_credit_final (L : Z.LightRun (jobs Z A cols) Q W I S U)
    (initial : ∀ y∈W, forestLoad (Z.lightOriginalCredits A cols W I) y≤forestLoad S.meter.selectedChildren y) :
    ∀ y∈W,forestLoad (L.rootedBill Z) y≤forestLoad U.meter.selectedChildren y := by
  intro y ym
  have paid := L.rooted_credit Z y
  have room := initial y ym
  omega

end BHPT.SmallCore.Regular.Layout
