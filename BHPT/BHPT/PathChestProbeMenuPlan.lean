module
public import BHPT.PathChestProbeGridRead

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.Binary BHPT.Nibble NativeSplit WeightedSplit

variable {v g j K c d : Nat} {S : Fin j → AtomTemplate v g}
  {T : List (AtomChoice S)} {w : Fin T.length → Rat}
  {D μ τ h e E ε : Rat} {ω : BulkSite v g j → Bool}


open BHPT.AtomPrep.PinMerge

/-- Uniform input to D and E. The constants, the menu and its rates
are chosen before the split or any of the legal paths. -/
structure MenuPlan (S : Fin j → AtomTemplate v g) (d k : Nat) (Δ : Rat) where
  T : List (AtomChoice S)
  w : Fin T.length→Rat
  K : Nat
  c : Nat
  D : Rat
  μ : Rat
  R : BulkPressures T w K c D μ
  unit : ∀ a,atomRawMass T a w=1
  τ : Rat
  h : Rat
  e : Rat
  E : Rat
  X : Rat
  ε : Rat
  τ0 : 0<τ
  τ1 : τ≤1
  h0 : 0≤h
  e0 : 0<e
  hc : h≤τ/8
  ec : e≤τ/8
  E0 : 0≤E
  X0 : 1≤X
  ε0 : 0<ε
  pos : ∀ b,0<matchingBit (1-h) b
  amp : ∀ b r,r≤2*K+1 → ((matchingBit (1-h) b)^r)⁻¹≤E
  slack : ∀ x,(∀ a,x≠jobToken a) → baseLoad T w x≤1-τ
  Samp : Nat
  sampleSmall : Samp≤v
  guestSmall : g≤2*v
  price : 8*R.price≤X/(Samp:Rat)
  degree : ∀ t∈T,∀ x,count t.2.edges (fun a => backupTouches a x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=S) t.1 then 2 else 0)
  K0 : Nat
  dp : 1≤d
  split : rawCutoff K0 e (exposure (E*X) (E*1) (2*K+1))≤Samp
  rows : (prelistStars v g j).length≤Samp^K0
  cap : c*v.log2^3≤v
  big : bulkVacancyCutoff K d k (D*E) (1-e) (D*E) (1-e) ε≤v
  gap : transferError d h e ε ≤ Δ

/-- The original menu's proved non-job slack pays every physical
edge's survival rate. No declaration of a job or a slot can supply
this slack for a physical token. -/
theorem MenuPlan.physical_survival {k d : Nat} {Δ : Rat} (M : MenuPlan S d k Δ)
    (edge : Edge v) : M.τ ≤ remain M.T M.w (physicalToken j edge) := by
  have h := M.slack (physicalToken j edge) (fun a => (job_physical_distinct a edge).symm)
  unfold remain
  grind only

theorem MenuPlan.reading {k : Nat} {Δ : Rat} (M : MenuPlan S d k Δ)
    (tests : List (BulkVacancy S)) (bound : ∀ W∈tests,W.Bound d) (many : tests.length≤v^k) :
    Nonempty (PaidReading M.T M.w tests Δ) := by
  obtain ⟨P⟩ := measure_menu M.R M.unit M.τ M.h M.e M.E M.X M.ε M.τ0 M.τ1 M.h0 M.e0
    M.hc M.ec M.E0 M.X0 M.ε0 M.pos M.amp M.slack M.Samp M.sampleSmall M.guestSmall M.price
    M.degree M.K0 d k M.dp M.split M.rows M.cap M.big tests bound many
  exact ⟨⟨P.paid,P.legal,fun W u => (P.read W u).shrink_price M.gap⟩⟩

end BHPT.PathCase.StageG
