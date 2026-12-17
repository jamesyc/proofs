module
public import BHPT.AtomBulkFinishVacancySet
public import BHPT.AtomBulkFinishVacancyPatch

@[expose] public section

/-! # One simultaneous actual mixed-vacancy payment theorem

The scale is a total natural function of the displayed rational and
natural constants. The input is local: literal supports and tuple
prices, single-token capacities and the original boundary cap.
There are no residual demands, tests of live conditional expectations,
or estimates on pairs of physical resources left to assume.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j K t : Nat} {S : Fin j→AtomTemplate v g}
    {T : List (AtomChoice S)} {w : Fin T.length→Rat}

def bulkVacancyFraction (K d : Nat) (L ν ε : Rat) : Rat :=
  bulkHostFraction K L ν ((d*d:Nat):Rat) ε

def bulkVacancyCutoff (K d e : Nat) (D μ L ν ε : Rat) : Nat :=
  let ρ := bulkVacancyFraction K d L ν ε
  let C := ((d*d:Nat):Rat)
  (2^16)+(2*K+2+d)+bulkReserveFloor ρ+
    matchingCutoff (2*K+2+d) d (K+e+8) 1 C C (bulkPairPrice K (D/μ)) (bulkTolerance ρ)

theorem realize_vacancy_tables (K d e : Nat) (D μ L ν ε : Rat)
    (dp : 1≤d) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε)
    (N : bulkVacancyCutoff K d e D μ L ν ε≤v)
    (cap : t*v.log2^3≤v) (R : BulkPressures T w K t D μ)
    (tests : List (BulkVacancy S)) (bound : ∀ W∈tests,W.Bound d)
    (many : tests.length≤v^e) (U : List (AtomChoice S)) (reserve : BulkReserve T U K L ν) :
    ∃ A : State (atomChoiceHypergraph T),
    ∃ result : BulkReceipt T U A (PinColor.copiesAt v (bulkVacancyFraction K d L ν ε)),
    ∀ W∈tests, Box (W.actual result.paid.choices -
      W.mean T (normalizedAtomWeight T w)) (ε*(v:Rat)) := by
  let C := ((d*d:Nat):Rat)
  let B := 2*K+2+d
  let ρ := bulkVacancyFraction K d L ν ε
  let η := bulkTolerance ρ
  let M := PinColor.copiesAt v ρ
  let P := bulkPairPrice K (D/μ)
  let p := normalizedAtomWeight T w
  have C0 : 0≤C := Rat.natCast_nonneg
  have η0 : 0<η := (bulkHostFraction_spec K L ν C ε L0 ν0 C0 ε0).2.2.1
  change (2^16)+B+bulkReserveFloor ρ+
    matchingCutoff B d (K+e+8) 1 C C P η ≤ v at N
  have v8 : 8≤v := by omega
  have Bv : 2*K+2+d≤v := by change B≤v; omega
  have logv : 16≤v.log2 := (Nat.le_log2 (Nat.ne_of_gt R.order)).mpr (by omega)
  have price := bulk_price_small K t R.scale R.order logv cap
  have ηV : bulkReserveFloor ρ≤v := by omega
  obtain ⟨M0,linear,square,one,two,total⟩ :=
    bulkReserveFloor_spec K L ν C ε L0 ν0 C0 ε0 v g ηV R.guests
  have B1 : 1≤B := by unfold B; omega
  have choose := bounded_rank_matching_at_cutoff B d (K+e+8) B1 1 C C P η
    Rat.le_refl C0 C0 (bulkPairPrice.nonneg K R.scale) η0
  have rank (f : Fin T.length) : ((atomChoiceHypergraph T).support f).length≤B := by
    have o := T[f.val].2.footprint_rank T[f.val].1
    have u := R.rank T[f.val].1
    exact Nat.le_trans o (by unfold B; omega)
  have size := bulk_deficit_size T w R.nonnegative R.pos R.degree R.attached
  have rows := bulk_job_count S size
  have bounds := VacancyRun.sizes T p dp size tests bound
  have data := VacancyRun.certificate (K:=K) T w R.nonnegative R.pos dp R.degree tests bound
  have many' := VacancyRun.dimension e T R.nd p tests v8 R.guests rows R.rank Bv many data
    (fun i m => (bounds i m).1)
  have rat {x : Nat} (b : x≤d*d*v) : (x:Rat)≤C*(v:Rat) := by
    have xle := Rat.natCast_le_natCast.mpr b
    rw [Rat.natCast_mul] at xle
    exact xle
  have cut : matchingCutoff B d (K+e+8) 1 C C P η≤v := by omega
  obtain ⟨A,_,done⟩ := choose v cut (atomChoiceHypergraph T) p
    (VacancyRun.rows tests) (VacancyRun.test T p) (VacancyRun.sites S) rank data
    (fun f => ⟨normalized_atom_weight_nonneg T w R.nonnegative R.pos f,
      candidate_weight_le_of_atom_stock T w R.nonnegative R.pos f,
      Rat.le_trans (R.individual (fun a => (R.attached a).1) f) price.1⟩)
    R.degree (fun x y => Rat.le_trans (R.pair x y) price.2)
    (fun i m => ⟨rat (bounds i m).1,rat (bounds i m).2⟩) many'
  have miss : ∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat)≤η*(v:Rat) :=
    fun i => actual_atom_vacancy_bound T A (atomDeficitMask S i) _ (done (.inl i)
      (List.mem_append_left _ (List.mem_map.mpr ⟨i,any_deficit_label i,rfl⟩)))
  obtain ⟨result⟩ := reserve.repair (M:=M) L0 ν0 R.order A η R.rank miss M0 linear square one two
  refine ⟨A,result,?_⟩
  intro W h
  have hit := done (.inr W) (List.mem_append_right _ (List.mem_map.mpr ⟨W,h,rfl⟩))
  change Box (actualTest A (BulkVacancy.test T p W)-referenceTest (BulkVacancy.test T p W))
    (η*(v:Rat)) at hit
  rw [W.read_actual,W.read_mean] at hit
  exact (W.after_repair (bound W h) result reserve R.rank p _ hit).weaken total

end BHPT.AtomPrep
