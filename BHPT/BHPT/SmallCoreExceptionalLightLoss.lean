module
public import BHPT.SmallCoreExceptionalLightMissingRun
public import BHPT.SmallCoreSelectedActualSingleton

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light RegularGreedy
open Regular.Layout.SpreadMarch HeavyDateRoster
variable {m t : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {trees : Family t} {A : Z.HeavyDateRoster trees} {cols : Fin 3→List (Fin (m+1+p))}
  {Q W : List (Fin (m+1+p))} {I : List (Fin t)} {S U : Z.LightWorld (t:=t)}
  (pairs : HeavyPairBook t (Fin (m+1+p)))

include pairs in
theorem LightRun.missing_small (L : Z.LightRun (jobs Z A cols) Q W I S U)
    (plain : L.noQuestionBan Z (jobs Z A cols) Q W)
    (oldW : ∀ i∈I,∀ u∈(A.date i).donors,(A.image i).image u∈W)
    (old : ∀ i,∀ u∈(jobs Z A cols i).old,(jobs Z A cols i).seed.image u∈Q→u∈(jobs Z A cols i).originalAux)
    (split : ∀ y∈W,y∉Q) (incl : ∀ c,cols c⊆Q)
    (x : Fin (m+1+p)) (xq : x∈Q)
    (price : ∀ i∈I,mass (jobs Z A cols i).originalSelected (tipCount (trees i))≤10009*Q.length)
    (min : ∀ i∈I,∀ u∈(jobs Z A cols i).originalSelected++(jobs Z A cols i).originalAux,10^50≤tipCount (trees i) u)
    (prior : ∀ y∈W,forestLoad (Z.lightOriginalCredits A cols W I) y≤forestLoad S.meter.selectedChildren y)
    (caps : U.meter.Caps Q.length p) (load : U.load Z x≤10300*Q.length)
    (aux : mass I (fun i=>original_aux_bill Z (jobs Z A cols i) x)≤10^33*Q.length)
    (cross : (targetsInto (Z.internalDebits++U.history) W x).length≤Q.length/(10^90)) :
    1000*L.missingInvoice Z (jobs Z A cols) x≤Q.length*Q.length := by
  let K := Q.length
  let E := targetsInto (Z.internalDebits++U.history) W x
  have price0 := L.missing_price Z pairs plain oldW split incl x (10009*K) price
  have occ := L.occupied_toll Z pairs x xq (10^50) old split min
  have funded := L.rooted_credit_final Z prior
  have bill := DegreeLedger.sum_map_le E (forestLoad (L.rootedBill Z) ·) (fun _=>2000000*K)
    (fun y ym=>Nat.le_trans (funded y (target_iff.mp ym).2) ((DonorMeters.donor_stop_bounds caps).2.1 y))
  change _≤mass E (fun _=>2000000*K) at bill
  rw [mass_const,Nat.mul_comm] at bill
  have amt0 : mass U.paidMarks (LightMark.single x)≤10300*K := by
    change U.oldLoad x+mass U.paidMarks (LightMark.single x)≤10300*K at load
    omega
  have reverse : 10^90*E.length≤K := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide +kernel)).mp cross
  let occCount := mass (L.completedRows Z pairs) (fun row=>completedOccup Z row x)
  have first : 10^50*occCount≤10300*K+10^33*K := by
    change 10^50*occCount+mass S.paidMarks (LightMark.single x)≤
      mass U.paidMarks (LightMark.single x)+mass I (fun i=>original_aux_bill Z (jobs Z A cols i) x) at occ
    omega
  have price : L.missingInvoice Z (jobs Z A cols) x≤10009*K*occCount+E.length*(2000000*K) :=
    Nat.le_trans price0 (Nat.add_le_add_left bill _)
  exact light_omitted_small first reverse price

end BHPT.SmallCore.Regular.Layout
