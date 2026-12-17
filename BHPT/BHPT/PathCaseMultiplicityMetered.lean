module
public import BHPT.PathCaseMultiplicityWatchTrace
public import BHPT.PathCaseMultiplicityRate
public import BHPT.AtomBulkFinishPairs

@[expose] public section

/-! Derive the full simultaneous original degree/signed test input
from the actual marked ordinary population and the existing
metered deck. The new finite threshold incorporates the number
of chronological rounds and the original reserve floor. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase

theorem metered_chronology_with_extra (K d : Nat) (D μ C L ν ε : Rat)
    (extra : Rat→Nat→Nat)
    (D0 : 0≤D/μ) (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε) :
    let Br := 2*K+2
    let Ucap : Rat := 2
    let ρ := bulkHostFraction K L ν C ε
    let η := bulkTolerance ρ
    ∃ P : RoundingSchedule Br 1 C Ucap Ucap η, ∃ cutoff : Nat,
    ∀ v≥cutoff, 2*P.J≤v ∧ extra (P.lam/residualTime P.surv Br P.J) P.J≤v ∧
    ∀ {g j t : Nat} {F : Fin j→AtomTemplate v g} {T : List (AtomChoice F)} {w : Fin T.length→Rat}
      (_cap : t*v.log2^3≤v) (_R : BulkPressures T w K t D μ)
      (W : List (BulkWatch F)) (_meter : ∀ i∈W,BulkMeter F C i) (_many : W.length≤v^d),
    let a := normalizedAtomWeight T w
    let G := atomChoiceHypergraph T
    let H := padRank G Br
    let I := bulkRows W
    let U := bulkSites F
    let τ := bulkTest T a
    let τ' := fun i=>liftTest Br (τ i)
    let U' := fun i=>(U i).map (oldSite T.length Br)
    let M := PinColor.copiesAt v ρ
    FractionalTests G a Br 1 C (BulkIndex F) I τ U ∧
    (∀ f∈I,((U f).length:Rat)≤Ucap*(v:Rat)) ∧
    (0<M ∧ η*(v:Rat)≤(M:Rat) ∧ (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat) ∧
      (M:Rat)*bulkOnePrice v K L ν ≤ 1/(100*((K:Rat)+1)) ∧
      (M:Rat)*(M:Rat)*bulkTwoPrice v K L ν ≤ 1/(100*((K:Rat)+1)) ∧
      η*(v:Rat)+((((K+3)*M:Nat):Rat)*C)≤ε*(v:Rat)) ∧
    ∃ A : CalibratedHistorySpec H P.J Br v (K+d+6) (fractionRows H a I τ') I τ' U' P.surv P.lam
      P.rowNoise (P.supportNoise*(v:Rat)) (2*(P.mixedNoise*(v:Rat))) P.rowNoise
      (Ucap*energyConstant Br C*P.lam*P.lam*(v:Rat)), A.weight=a := by
  intro Br Ucap ρ η
  have C0 : 0≤C := by grind
  have η0 : 0<η := (bulkHostFraction_spec K L ν C ε L0 ν0 C0 ε0).2.2.1
  obtain ⟨P,H,ready⟩ := chronological_watch_ready K (K+d+6) (bulkPairPrice K (D/μ)) Ucap C η
    (bulkPairPrice.nonneg K D0) (by decide) C1 η0
  refine ⟨P,H+2^16+Br+bulkReserveFloor ρ+2*P.J+extra (P.lam/residualTime P.surv Br P.J) P.J,?_⟩
  intro v big
  refine ⟨by omega,by omega,?_⟩
  intro g j t F T w cap R W meter many
  intro a G G' I U τ τ' U' M
  have lg : 16≤v.log2 := (Nat.le_log2 (Nat.ne_of_gt R.order)).mpr (by omega)
  have pressure := bulk_price_small K t R.scale R.order lg cap
  have sizes := bulk_deficit_size T w R.nonnegative R.pos R.degree R.attached
  have jv := bulk_job_count F sizes
  have floorV : bulkReserveFloor ρ≤v := by omega
  have payments := bulkReserveFloor_spec K L ν C ε L0 ν0 C0 ε0 v g floorV R.guests
  have width (n : Nat) (le : n≤2*v) : (n:Rat)≤Ucap*(v:Rat) := by
    simpa only [Ucap,Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr le
  have many' := bulk_dimension_bound d T R.nd a W (by omega) R.guests jv R.rank
    (by change Br≤v; omega) many
  obtain ⟨cert,size,co⟩ := ready v (by omega) F T w W R.nonnegative R.pos R.rank
    (fun f=>Rat.le_trans (R.individual (fun a=>(R.attached a).1) f) pressure.1)
    R.degree (fun x y=>Rat.le_trans (R.pair x y) pressure.2)
    (fun i=>width _ (Nat.le_trans (sizes i) (by omega)))
    (fun W h=>(meter W h).bounded C0) (fun W h=>width _ ((meter W h).width R.guests)) many'
  exact ⟨cert,size,payments,co⟩

theorem metered_chronology_at_cutoff (K d : Nat) (D μ C L ν ε Amax : Rat)
    (D0 : 0≤D/μ) (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε) :
    let Br := 2*K+2
    let Ucap : Rat := 2
    let ρ := bulkHostFraction K L ν C ε
    let η := bulkTolerance ρ
    ∃ P : RoundingSchedule Br 1 C Ucap Ucap η, ∃ cutoff : Nat,
    ∀ v≥cutoff, 2*P.J≤v ∧ stageBTailCut P.J Amax≤v ∧
    ∀ {g j t : Nat} {F : Fin j→AtomTemplate v g} {T : List (AtomChoice F)} {w : Fin T.length→Rat}
      (_cap : t*v.log2^3≤v) (_R : BulkPressures T w K t D μ)
      (W : List (BulkWatch F)) (_meter : ∀ i∈W,BulkMeter F C i) (_many : W.length≤v^d),
    let a := normalizedAtomWeight T w
    let G := atomChoiceHypergraph T
    let H := padRank G Br
    let I := bulkRows W
    let U := bulkSites F
    let τ := bulkTest T a
    let τ' := fun i=>liftTest Br (τ i)
    let U' := fun i=>(U i).map (oldSite T.length Br)
    let M := PinColor.copiesAt v ρ
    FractionalTests G a Br 1 C (BulkIndex F) I τ U ∧
    (∀ f∈I,((U f).length:Rat)≤Ucap*(v:Rat)) ∧
    (0<M ∧ η*(v:Rat)≤(M:Rat) ∧ (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat) ∧
      (M:Rat)*bulkOnePrice v K L ν ≤ 1/(100*((K:Rat)+1)) ∧
      (M:Rat)*(M:Rat)*bulkTwoPrice v K L ν ≤ 1/(100*((K:Rat)+1)) ∧
      η*(v:Rat)+((((K+3)*M:Nat):Rat)*C)≤ε*(v:Rat)) ∧
    ∃ A : CalibratedHistorySpec H P.J Br v (K+d+6) (fractionRows H a I τ') I τ' U' P.surv P.lam
      P.rowNoise (P.supportNoise*(v:Rat)) (2*(P.mixedNoise*(v:Rat))) P.rowNoise
      (Ucap*energyConstant Br C*P.lam*P.lam*(v:Rat)), A.weight=a := by
  exact metered_chronology_with_extra K d D μ C L ν ε (fun _ J=>stageBTailCut J Amax)
    D0 C1 L0 ν0 ε0

end BHPT.AtomPrep
