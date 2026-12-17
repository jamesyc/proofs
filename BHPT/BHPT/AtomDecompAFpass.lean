module
public import BHPT.AtomDecompAFsource
public import BHPT.AtomDecompAFguard

@[expose] public section

/-! From the tape receipts and first laws to every entry of an active
report, using exactly one price expression rather than an unwritten
list of separately assumed local tolerances. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary PinColor BulkPattern AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X) (δ e : Rat)

/-- Can be filled by a plan for a fixed crop or by a larger catalogue
uniform in the possible late crops. -/
def Observed : Prop :=
  ∀ h j w,A.pinSite h j=⟨i,w⟩ → ∀ a∈D.atGuest i,w∈R.roster i .primary [] a →
    0<(B.job a).fixed → ∀ x,T.width a x≠0 →
      M.receipt h δ e ((T.item a x).probe B.supply B.bank.probability h B.amp
        (Rat.le_trans (by decide) B.window.constant) B.rate)

theorem observed_from {S : PinSurvey R B.paint} (stat : B.survey=S)
    (menu : ∀ q∈S.columns X,q.Read B.paint M.d M.k M.ω M.σ δ e)
    (active : T.factor≠0) :
    T.Observed A M δ e :=
  fun h j w o _ m _ _ _ k => T.column_read A M δ e stat menu active h j w o m k

def Aligned (X : BulkHubOffer B.paint A.hub) (d : Rat) : Prop :=
  ∀ (a : Fin D.jobs.length) (x : Fin v),R.pinType A a=some x →
    ProfileNear (X.profile x) (B.cell a).source.first d

theorem passed {Y G : Nat} {P d ε : Rat}
    (typed : Aligned (B:=B) A X d) (read : T.Observed A M δ e)
    (thin : B.Sparse)
    (low : ∀ h : A.HostHub,v≤Y*h.val.pins)
    (old : ∀ h : A.HostHub,(guardTargets A.hub M.old M.sk M.Z M.radius h.val).length≤G)
    (z0 : 0≤M.ζ) (p0 : 0≤P) (e0 : 0≤e) (d0 : 0≤d)
    (price : M.limit Y G (3*B.radius) B.amp B.floor P e δ d≤ε) :
    T.Tested A M P δ e ε := by
  intro h j w o a m p x k _ f _
  refine ⟨read h j w o a m p f x k,d,typed a _ (R.type_at A m o p),?_⟩
  apply Rat.le_trans _ price
  exact M.within_limit h ((T.item a x).tipLink B.supply B.bank.probability)
    (low h) (old h) (B.ban_limit thin _) z0 p0 e0 d0
      (Rat.pow_nonneg B.survey.amp0) (B.unit_cap _)

end BHPT.AtomPrep.PinMerge.BulkReport
