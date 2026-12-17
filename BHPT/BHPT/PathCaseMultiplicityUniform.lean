module
public import BHPT.NibbleUniformMatching
public import BHPT.PathCaseMultiplicityCalibrated

@[expose] public section

namespace BHPT.PathCase
open Coins Nibble Binary

/-- The physical ordinary probability law exists at the same large-order
cutoff and with the same scalar budgets as the legacy matching theorem.
The original fractional weights remain visible in the witness. -/
theorem uniform_original_history (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    ∃ P : RoundingSchedule B D C Ucap Tcap η, ∃ N₀ : Nat, ∀ N≥N₀,
    ∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length=B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+2*L.length≤N^K →
      ∃ A : CalibratedHistorySpec G P.J B N K (fractionRows G a L T) L T U P.surv P.lam
        P.rowNoise (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
        (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)),
        A.weight=a := by
  obtain ⟨P,H,h⟩ := uniform_fractional_ready B D K B1 C Ucap Tcap Pair η C1 U0 T0 Pair0 η0
  refine ⟨P,H,?_⟩
  intro N Nbig ι v m G a L T U rank data nonneg unit pair linear many
  obtain ⟨N2,proof⟩ := h N Nbig G a L T U rank data nonneg unit pair linear many
  have r0 := Rat.le_of_lt P.r0
  exact ⟨⟨B1,N2,rank,P.surv0,P.surv1,Rat.add_nonneg r0 r0,a,
    fun i S inv=>proof i.val i.isLt S inv⟩,rfl⟩

end BHPT.PathCase
