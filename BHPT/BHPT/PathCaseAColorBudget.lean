module
public import BHPT.PathCaseAActualSeatArea

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

/-- The installed hub list and the future tuple rows use the same
finite sample scale. Its bases are measured once from the original host.
No condition depends on a sampled slot or a paid label. -/
structure PathColorRails (v C j D n d M c : Nat) : Prop where
  order : 0<v
  pos : 0<C
  price : 0<M
  large : commonAmplificationCutoff (30*C^3) (j*3)≤v
  color : c+1≤2^(C*(v.log2.log2+1)^j)
  degree : D+1≤2^(C*(v.log2.log2+1)^j)
  steps : n≤C*(v.log2.log2+1)^j
  reach : d+1≤C*(v.log2.log2+1)^j
  coefficient : M≤2^(C*(v.log2.log2+1)^j)

namespace PathColorRails
variable {C j D n d M : Nat} (S : PathColorRails v C j D n d M c)
include S

theorem tuple_ready (t : AtomTupleForecast v g c)
    (norm : ((v^t.free:Nat):Rat)*t.range≤(M:Rat))
    (width : t.tags.length+1≤2^(C*(v.log2.log2+1)^j)) :
    TupleCreditFits (sampleScale v) (t.widthCap D (M:Rat),t.totalCap D (M:Rat)) ∧
    TupleCreditFits (sampleScale v) t.colorCredit ∧
    TupleCreditFits (sampleScale v) (t.mergeCredit n d D) :=
  actual_tuple_read_credits_fit t S.order D n d M S.price norm
    (bulk_amplifier_from_cutoff C j S.pos v S.large t.tags.length c D n d M
      width S.color S.degree S.steps S.reach S.coefficient)

theorem ordinary_ready (P : BulkPaint v g c) (H : List (HubPlacement v g)) (rounds : P.rounds=n)
    (names : P.bank.named (rosterHome H)) (bound : ∀ x,(rosterIncidence H x).length≤D)
    (y : BulkColumn v g c) (norm : y.Calibrated M)
    (width : y.arity+1≤2^(C*(v.log2.log2+1)^j)) :
    VerifiedReadBudget (allNativePorts v g) (y.early P) (sampleScale v) ∧
    (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (y.middle P d k) (sampleScale v)) ∧
    (∀ k ω,VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (y.late P d k ω) (sampleScale v)) := by
  have q := bulk_amplifier_from_cutoff C j S.pos v S.large y.arity c D n d M
    width S.color S.degree S.steps S.reach S.coefficient
  rw [←rounds] at q
  exact y.verified P d (rosterHome H) names (rosterIncidence H) (roster_incidence_coverage H)
    D bound M S.order S.price norm q

theorem installed_hub_ready (P : BulkPaint v g c) (H : List (HubPlacement v g)) (A : BulkHubOffer P H)
    (rounds : P.rounds=n) (norm : P.bank.scale*A.upper≤(M:Rat))
    (low : ∀ h∈H,v≤D*h.pins)
    (arity : 3≤2^(C*(v.log2.log2+1)^j))
    (a : NativeHubOffer v g) (mem : a∈installedRosterOffers H A.active) :
    VerifiedReadBudget (allNativePorts v g) (a.outerRows P.bank P.rounds) (sampleScale v) ∧
    ∀ keep,let t := P.bank.hubOfferTest P.rounds keep a
      TupleCreditFits (sampleScale v) (t.rowCredit (2^P.rounds) P.rounds d,t.totalCredit (2^P.rounds) P.rounds d) := by
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp mem
  have q := bulk_amplifier_from_cutoff C j S.pos v S.large 2 0 D n d M arity
    (Nat.le_trans (by decide) arity) S.degree S.steps S.reach S.coefficient
  rw [←rounds] at q
  exact installed_hub_sample_fit P.bank H A.mask A.profile h.val (A.active h.val h.property)
    S.order A.unique h.property A.upper A.upper0 A.lines A.mass (A.limit h.val h.property)
    P.rounds d D M S.price norm (low h.val h.property) q

end PathColorRails
end BHPT.AtomPrep.PinMerge
