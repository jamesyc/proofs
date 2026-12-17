module
public import BHPT.PathCaseMultiplicityUniform
public import BHPT.NibblePadRankTests

@[expose] public section

namespace BHPT.PathCase
open Coins Nibble Binary

/-- The actual dated run uses the same private padding and the same
public assignment coordinates as the bounded-rank bulk theorem. -/
theorem padded_uniform_history (B D K : Nat) (B1 : 1≤B)
    (C Ucap Tcap Pair η : Rat) (C1 : 1≤C) (U0 : 0≤Ucap)
    (T0 : 0≤Tcap) (Pair0 : 0≤Pair) (η0 : 0<η) :
    ∃ P : RoundingSchedule B D C Ucap Tcap η, ∃ N₀ : Nat, ∀ N≥N₀,
    ∀ {ι : Type} {v m : Nat} (G : Hypergraph v m)
      (a : Fin m→Rat) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v)),
      (∀ e,(G.support e).length≤B) →
      FractionalTests G a B D C ι L T U →
      (∀ e,0≤a e ∧ a e≤1 ∧ a e≤Pair/(N.log2:Rat)^3) →
      (∀ x,rowStock (initial G) x a≤1) →
      (∀ x y,pairMass (List.finRange m) (addressIncidence (initial G)) a x y≤Pair/(N.log2:Rat)^3) →
      (∀ t∈L,((T t).length:Rat)≤Tcap*(N:Rat) ∧ ((U t).length:Rat)≤Ucap*(N:Rat)) →
      (fractionRows G a L T).length+m*B+2*L.length≤N^K →
      let G' := padRank G B
      let T' i := liftTest B (T i)
      let U' i := (U i).map (oldSite m B)
      ∃ A : CalibratedHistorySpec G' P.J B N K (fractionRows G' a L T') L T' U' P.surv P.lam
        P.rowNoise (P.supportNoise*(N:Rat)) (2*(P.mixedNoise*(N:Rat))) P.rowNoise
        (Tcap*energyConstant B C*P.lam*P.lam*(N:Rat)),
        A.weight=a := by
  obtain ⟨P,H,go⟩ := uniform_original_history B D K B1 C Ucap Tcap Pair η C1 U0 T0 Pair0 η0
  refine ⟨P,H,?_⟩
  intro N Nbig ι v m G a L T U rank tests weights degrees pairs sizes many
  let G' := padRank G B
  let T' j := liftTest B (T j)
  let U' j := (U j).map (oldSite m B)
  have l0 : 0≤(N.log2:Rat)^3 := Rat.pow_nonneg Rat.natCast_nonneg
  have ip : 0≤((N.log2:Rat)^3)⁻¹ := by
    by_cases h : (N.log2:Rat)^3=0
    · rw [h,Rat.inv_zero]; exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne l0 (fun e=>h e.symm)))
  have p0 : 0≤Pair/(N.log2:Rat)^3 := Rat.mul_nonneg Pair0 ip
  exact go N Nbig G' a L T' U' (pad_rank_exact G B rank)
    (lift_fractional_tests G B D C a L T U tests) (fun e=>(weights e).1)
    (padded_row_bound G B a degrees (fun e=>(weights e).2.1))
    (padded_pair_bound G B a _ p0 (fun e=>(weights e).2.2) pairs)
    (fun t ht=>by simpa only [T',U',liftTest,List.length_map] using sizes t ht)
    (by simpa only [G',T',pad_rows_count] using many)

theorem projected_endpoint_coordinates {v m : Nat} (G : Hypergraph v m) (B : Nat)
    (A : State (padRank G B)) (e : Fin m) : e∈(projectPad G B A).matching ↔ e∈A.matching := Iff.rfl

end BHPT.PathCase
