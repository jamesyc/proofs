module
public import BHPT.AtomBulkFinishMatching
public import BHPT.AtomBulkFinishSites

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j M K : Nat} {S : Fin j → AtomTemplate v g}

/-- A literal reserve table. It uses the same originally labelled jobs as
the ordinary table but need not use the same set of tuples. Each of its
coefficients is a *raw*, not yet normalized, weight. -/
structure BulkReserve (T U : List (AtomChoice S)) (K : Nat) (L μ : Rat) where
  weight : Fin U.length → Rat
  nonnegative : ∀ f, 0 ≤ weight f
  stock : ∀ a, μ ≤ atomRawMass U a weight
  point : ∀ a, ∀ f∈jobCandidateIDs U a, ((v^(S a).free:Nat):Rat)*weight f ≤ L
  distinct : U.Nodup
  fixed : ∀ a, (S a).fixed ≤ 2
  incident : ∀ a, (S a).freeIncident
  degree : ∀ t∈U, ∀ x, count t.2.edges (fun e => backupTouches e x) ≤
    (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := S) t.1 then 2 else 0)
  edgeColor : Edge v → Bool
  slotColor : Fin g × Fin v → Bool
  ordinaryEdge : ∀ t∈T, ∀ e∈t.edges,edgeColor e=true
  ordinarySlot : ∀ t∈T, ∀ s∈t.slots,slotColor s=true
  reserveEdge : ∀ t∈U, ∀ e∈t.edges,edgeColor e=false
  reserveSlot : ∀ t∈U, ∀ s∈t.slots,slotColor s=false

def bulkOnePrice (v K : Nat) (L μ : Rat) : Rat :=
  ((2*K:Nat):Rat)*((L/μ)/(v:Rat))

def bulkTwoPrice (v K : Nat) (L μ : Rat) : Rat :=
  ((K*K:Nat):Rat)*((L/μ)/((v*v:Nat):Rat))

theorem BulkReserve.repair {T U : List (AtomChoice S)} {L μ : Rat} (plan : BulkReserve T U K L μ)
    (L0 : 0≤L) (μ0 : 0<μ) (v0 : 0<v) (A : State (atomChoiceHypergraph T))
    (η : Rat) (rank : ∀ a,(S a).free≤K)
    (miss : ∀ i,(count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat)≤η*(v:Rat))
    (M0 : 0<M) (linear : η*(v:Rat)≤(M:Rat)) (square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
    (one : (M:Rat)*bulkOnePrice v K L μ ≤ 1/(100*((K:Rat)+1)))
    (two : (M:Rat)*(M:Rat)*bulkTwoPrice v K L μ ≤ 1/(100*((K:Rat)+1))) :
    Nonempty (BulkReceipt T U A M) := by
  have scale : 0 ≤ L/μ := Rat.mul_nonneg L0 (Rat.le_of_lt (Rat.inv_pos.mpr μ0))
  have one0 : 0 ≤ (L/μ)/(v:Rat) := Rat.mul_nonneg scale (Rat.le_of_lt
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have two0 : 0 ≤ (L/μ)/((v*v:Nat):Rat) := Rat.mul_nonneg scale (Rat.le_of_lt
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))))
  let law (a : Fin j) := normalized_position_law U a plan.distinct plan.weight
    plan.nonnegative L μ L0 μ0 plan.stock v0 (plan.point a)
  exact backup_bulk_state T U A K M0 _ _ η (Rat.mul_nonneg Rat.natCast_nonneg one0)
    (Rat.mul_nonneg Rat.natCast_nonneg two0) rank plan.fixed miss linear square
    (fun a => (law a).toBackup U a K (rank a) _ _ one0 two0 (plan.incident a))
    one two plan.degree (bulk_separated_tables T U plan.edgeColor plan.slotColor
      plan.ordinaryEdge plan.ordinarySlot plan.reserveEdge plan.reserveSlot A)

theorem BulkReceipt.corrected {T U : List (AtomChoice S)}
    {A : State (atomChoiceHypergraph T)} (R : BulkReceipt T U A M)
    (W : BulkWatch S) (p : Fin T.length → Rat) (b r : Rat)
    (selected : Box (W.cost (paidChoices T A)-W.mean T p) b)
    (extra : Box (W.cost R.repair.paid) r) : Box (W.cost R.paid.choices-W.mean T p) (b+r) := by
  have add : W.cost R.paid.choices = W.cost (paidChoices T A)+W.cost R.repair.paid := by
    simp only [R.exactChoices,BulkWatch.cost,List.map_append,List.sum_append]
  have e : W.cost R.paid.choices-W.mean T p =
      (W.cost (paidChoices T A)-W.mean T p)+W.cost R.repair.paid := by grind
  rw [e]
  exact selected.add extra

def bulkCutoff (K degreePower : Nat) (P Q C η : Rat) : Nat :=
  matchingCutoff (2*K+2) 1 degreePower C Q Q P η + 1

/-- A host-independent threshold for a *single* ordinary matching and
literal backup sweep. For the chosen state, the tests and the receipt
refer to exactly the same list of purchases. -/
theorem choose_watched_bulk_explicit (K degreePower : Nat) (P Q C η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (η0 : 0<η) :
    ∀ v≥bulkCutoff K degreePower P Q C η,∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (L : List (BulkWatch S)) (_nonnegative : ∀ f,0≤w f)
      (_stock : ∀ a,0<atomRawMass T a w)
      (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g, (count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_bound : ∀ W∈L,W.bounded C) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_many : bulkDimension T (normalizedAtomWeight T w) K L ≤ v^degreePower)
      (U : List (AtomChoice S)) (D μ : Rat) (_plan : BulkReserve T U K D μ)
      (_D0 : 0≤D) (_μ0 : 0<μ) (M : Nat) (_M0 : 0<M) (_linear : η*(v:Rat)≤(M:Rat))
      (_square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
      (_one : (M:Rat)*bulkOnePrice v K D μ ≤ 1/(100*((K:Rat)+1)))
      (_two : (M:Rat)*(M:Rat)*bulkTwoPrice v K D μ ≤ 1/(100*((K:Rat)+1))),
      ∃ A : State (atomChoiceHypergraph T), ∃ R : BulkReceipt T U A M,
        ∀ W∈L, Box (W.cost (paidChoices T A) - W.mean T (normalizedAtomWeight T w)) (η*(v:Rat)) ∧
          ∀ b,Box (W.cost R.repair.paid) b →
            Box (W.cost R.paid.choices-W.mean T (normalizedAtomWeight T w)) (η*(v:Rat)+b) := by
  have choose := choose_watched_atoms_explicit K degreePower P Q C η P0 Q0 C1 η0
  intro v vv g j S T w L w0 stock rank individual degrees pairs size bound width many
    U D μ plan D0 μ0 M M0 linear square one two
  unfold bulkCutoff at vv
  obtain ⟨A,miss,measured⟩ := choose v (by omega) S T w L w0 stock rank individual degrees
    pairs size bound width many
  obtain ⟨R⟩ := plan.repair D0 μ0 (by omega) A η rank miss M0 linear square one two
  exact ⟨A,R,fun W h => ⟨measured W h,fun b e => R.corrected W _ _ b (measured W h) e⟩⟩

theorem choose_watched_bulk (K degreePower : Nat) (P Q C η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (η0 : 0<η) :
    ∃ v₀ : Nat,∀ v≥v₀,∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (L : List (BulkWatch S)) (_nonnegative : ∀ f,0≤w f)
      (_stock : ∀ a,0<atomRawMass T a w)
      (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g, (count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_bound : ∀ W∈L,W.bounded C) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_many : bulkDimension T (normalizedAtomWeight T w) K L ≤ v^degreePower)
      (U : List (AtomChoice S)) (D μ : Rat) (_plan : BulkReserve T U K D μ)
      (_D0 : 0≤D) (_μ0 : 0<μ) (M : Nat) (_M0 : 0<M) (_linear : η*(v:Rat)≤(M:Rat))
      (_square : (g:Rat)*(η*(v:Rat))≤((2*M*M:Nat):Rat))
      (_one : (M:Rat)*bulkOnePrice v K D μ ≤ 1/(100*((K:Rat)+1)))
      (_two : (M:Rat)*(M:Rat)*bulkTwoPrice v K D μ ≤ 1/(100*((K:Rat)+1))),
      ∃ A : State (atomChoiceHypergraph T), ∃ R : BulkReceipt T U A M,
        ∀ W∈L, Box (W.cost (paidChoices T A) - W.mean T (normalizedAtomWeight T w)) (η*(v:Rat)) ∧
          ∀ b,Box (W.cost R.repair.paid) b →
            Box (W.cost R.paid.choices-W.mean T (normalizedAtomWeight T w)) (η*(v:Rat)+b) := by
  exact ⟨_,choose_watched_bulk_explicit K degreePower P Q C η P0 Q0 C1 η0⟩

end BHPT.AtomPrep
