module
public import BHPT.PathCaseP3Ready
public import BHPT.AtomBulkOuterHook

@[expose] public section

/-! The same frozen draw simultaneously satisfies the raw reserve,
ordinary native forecasts, and mixed P3 early tests. This receipt
is the witness that feeds the later conditional observer roster. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble BHPT.TerminalMoments
variable {v g c : Nat}

def P3Outer (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (R : List (RawQuery v g)) (P : BulkPaint v g c) (X : List (P3Read v g c))
    (δ q ρ : Rat) (s : Fin g→Rat) (keep : BulkKeep v g) : Prop :=
  ∃ ω∈outcomes (coordinates v g),realKeep ω=keep ∧
    (∀ t∈R,Box ((t.actual (raw ω):Rat)*(v:Rat)⁻¹-t.forecast q s) δ) ∧
    (∀ y,Box (((ParityRaw.hits L excluded (raw ω) y).length:Rat)*(v:Rat)⁻¹-
      ParityRaw.forecast L excluded q s y) δ) ∧
    (∀ t∈X,GoodRead (coordinates v g) (probability q ρ s) δ ω (t.early P))

theorem p3_outer_hook (L : LeafRoster v g) (excluded : Fin v→Fin v→Bool)
    (K k b B : Nat) (k2 : 2≤k) (b0 : 0<b) (B0 : 0<B)
    (δ q ρ : Rat) (s : Fin g→Rat) (δ0 : 0<δ) (hq : 0≤q ∧ q≤1)
    (ρ0 : 0<ρ) (ρ1 : ρ≤1) (hs : ∀ i,0≤s i ∧ s i≤ρ)
    (R : List (RawQuery v g)) (sizes : R.length+v≤(sampleScale v)^K)
    (ranks : ∀ t∈R,t.rank≤k) (count : L.count≤b*v) (guests : g≤b*v)
    (p : ∀ x,L.parentCount x≤B) (j : ∀ i,L.guestCount i≤B)
    (read : B≤(sampleScale v)^2) (big : hookCutoff (K+1) k b δ≤v)
    (P : BulkPaint v g c) (X : List (P3Read v g c))
    (mX : X.length≤(sampleScale v)^K)
    (bud : ∀ t∈X,VerifiedReadBudget (coordinates v g) (t.early P) (sampleScale v)) :
    OuterKeepHook v g K (sampleScale v) (keepLaw q ρ) δ (P3Outer L excluded R P X δ q ρ s) := by
  intro H mH h
  let U := sampleScale v
  have h16 := (Nat.max_le.mp big).1
  have u2 : 2≤U := by
    have n := (Nat.le_log2 (by omega : v≠0)).mpr (show 2^4≤v from h16)
    change 2≤2^(v.log2/4)
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v.log2/4 by omega)
  have u := Nat.mul_le_mul_left (U^K) u2
  rw [←Nat.pow_succ] at u
  change U^K*2≤U^(K+1) at u
  have total : H.length+X.length≤U^(K+1) := by
    change H.length≤U^K at mH
    change X.length≤U^K at mX
    omega
  have wide : R.length+v≤U^(K+1) := by
    change R.length+v≤U^K at sizes
    omega
  obtain ⟨ω,out,measure,incoming,native,marked⟩ :=
    choose_hook_mixed L excluded (K+1) k b B k2 b0 B0 δ q ρ s δ0 hq ρ0 ρ1 hs
      R wide ranks count guests p j read big H X (fun t=>t.early P) total h bud
  exact ⟨realKeep ω,keep_outcome ω,⟨ω,out,rfl,measure,incoming,marked⟩,native⟩

namespace P3Outer
variable {L : LeafRoster v g} {excluded : Fin v→Fin v→Bool}
    {R : List (RawQuery v g)} {P : BulkPaint v g c} {X : List (P3Read v g c)}
    {δ q ρ : Rat} {s : Fin g→Rat} {k : BulkKeep v g}
    (h : P3Outer L excluded R P X δ q ρ s k)

noncomputable def tape : Address v g→Bool := Classical.choose h

theorem selected : realKeep h.tape=k := (Classical.choose_spec h).2.1

theorem early (t : P3Read v g c) (ht : t∈X) :
    GoodRead (coordinates v g) (probability q ρ s) δ h.tape (t.early P) :=
  (Classical.choose_spec h).2.2.2.2 t ht

noncomputable def extraMiddle (d : Nat) (t : P3Read v g c) :
    List (RangedRead (PlanAddress (bulkPlanSize P k))) :=
  h.selected ▸ t.middle P d h.tape

noncomputable def extraLate (d : Nat) (w : PlanAddress (bulkPlanSize P k)→Bool)
    (t : P3Read v g c) : List (RangedRead (ColorAddress (NativePort v g) c)) :=
  t.late P d h.tape (h.selected.symm ▸ w)

private theorem transported_middle_budget (P : BulkPaint v g c) (t : P3Read v g c)
    (d Q : Nat) (k : BulkKeep v g) (ω : Address v g→Bool) (eq : realKeep ω=k) :
    VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds)
      (eq ▸ t.middle P d ω) Q ↔
    VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (t.column.middle P d k) Q := by
  subst k
  exact t.middle_budget P d ω Q

private theorem transported_late_budget (P : BulkPaint v g c) (t : P3Read v g c)
    (d Q : Nat) (k : BulkKeep v g) (ω : Address v g→Bool) (eq : realKeep ω=k)
    (w : PlanAddress (bulkPlanSize P k)→Bool) :
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (t.late P d ω (eq.symm ▸ w)) Q ↔
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (t.column.late P d k w) Q := by
  subst k
  exact t.late_budget P d ω w Q

theorem middle_budget (d Q : Nat) (t : P3Read v g c) :
    VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (h.extraMiddle d t) Q ↔
    VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (t.column.middle P d k) Q :=
  transported_middle_budget P t d Q k h.tape h.selected

theorem late_budget (d Q : Nat) (w : PlanAddress (bulkPlanSize P k)→Bool) (t : P3Read v g c) :
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g)) (h.extraLate d w t) Q ↔
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g)) (t.column.late P d k w) Q :=
  transported_late_budget P t d Q k h.tape h.selected w

private theorem transported_transfer (P : BulkPaint v g c) (t : P3Read v g c)
    (d : Nat) (k : BulkKeep v g) (ω : Address v g→Bool) (eq : realKeep ω=k)
    (w : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (q ρ : Rat) (p : Fin g→Rat) (s lo e δ : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (outer : GoodRead (coordinates v g) (probability q ρ p) δ ω (t.early P))
    (mid : GoodRead (planAddresses (bulkPlanSize P k) P.rounds) (planProb s) δ w (eq ▸ t.middle P d ω))
    (late : GoodRead (colorTapeAddresses P.stock (allNativePorts v g))
      (colorTapeProb P.stock) δ σ (t.late P d ω (eq.symm ▸ w))) :
    Box (scoreOf (t.late P d ω (eq.symm ▸ w)) σ-
      expectation (probability q ρ p) (coordinates v g) (scoreOf (t.early P)))
      (3*δ+e*((List.finRange t.column.count).map fun i=>
        if paidMarks t.markers ω i then (t.column.coeff i).abs else 0).sum) := by
  subst k
  exact t.paint_transfer P d ω w σ q ρ p s lo e δ s0 s1 lo0 low e0 gain outer mid late

theorem transfer (d : Nat) (t : P3Read v g c) (ht : t∈X)
    (w : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (p lo e : Rat)
    (p0 : 0≤p) (p1 : p≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(p-2*p^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (mid : GoodRead (planAddresses (bulkPlanSize P k) P.rounds) (planProb p) δ w (h.extraMiddle d t))
    (late : GoodRead (colorTapeAddresses P.stock (allNativePorts v g)) (colorTapeProb P.stock) δ σ
      (h.extraLate d w t)) :
    Box (scoreOf (h.extraLate d w t) σ-
      expectation (probability q ρ s) (coordinates v g) (scoreOf (t.early P)))
      (3*δ+e*((List.finRange t.column.count).map fun i=>
        if paidMarks t.markers h.tape i then (t.column.coeff i).abs else 0).sum) :=
  transported_transfer P t d k h.tape h.selected w σ q ρ s p lo e δ p0 p1 lo0 low e0 gain
    (h.early t ht) mid late

end P3Outer
end BHPT.PathCase.RawThin
