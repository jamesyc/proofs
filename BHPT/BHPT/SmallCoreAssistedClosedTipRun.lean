module
public import BHPT.SmallCoreClosedFrameBook

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

variable {F : Fin w→Tree} {Q W : List (Fin w)} {q n b K d : Nat}
variable (M : IterationParameters Q W q n b d)

namespace ClosedTransfers
noncomputable def newTipCharge {L : List (ClosedGuest F q K n b)} {r : Nat}
    {first : IterationStock M L r} {last : IterationStock M ([] : List (ClosedGuest F q K n b)) d} :
    ClosedTransfers M first last→List (Fin w×Nat)
  | .finish _ => []
  | .more _ receipt _ _ _ later => newTipCharge later++tipCharge receipt.embedding W
end ClosedTransfers

/-- Repeat the real small-assisted native step with *both* donor
degree and measured original pending-leaf budgets. Saturated hosts
are masked from the original entire candidate set at every date. -/
theorem run_closed_ledger_exact_book (Klarge : 3000000000000≤K)
    (L : List (ClosedGuest F q K n b)) {r : Nat}
    (past : IterationStock M L r) (bill : List (Fin w×Nat))
    (threshold bump maxSize allowance : Nat)
    (positive : 0<threshold)
    (ratio : d*maxSize≤threshold*allowance)
    (room : 1+M.donorBanCap+allowance+q/1000+b+2+
      max (M.donorThreshold+b) M.panelDegree+2*M.panelDegree≤W.length)
    (massBefore : mass bill Prod.snd≤r*maxSize)
    (loadBefore : ∀ y,forestLoad bill y≤threshold+bump)
    (distinct : (pairHeads (roundArcs L)).Nodup)
    (inside : pairHeads (roundArcs L)⊆Q)
    (scales : ∀ g∈L,(F g.id).coreLabels.length≤b ∧ (F g.id).coreGraph.edges.length≤b ∧
      2≤(F g.id).size ∧ (F g.id).size≤maxSize ∧ ∀ u,tipCount (F g.id) u≤bump) :
    ∃ last : IterationStock M ([] : List (ClosedGuest F q K n b)) d,
    ∃ R : ClosedTransfers M past last,
      (∀ y,forestLoad (R.newTipCharge M++bill) y≤threshold+bump) ∧
      mass (R.newTipCharge M++bill) Prod.snd≤d*maxSize ∧ R.ExactBook := by
  induction L generalizing r bill with
  | nil =>
    have same : r=d := by simpa using past.stepCount
    subst r
    exact ⟨past,.finish past,loadBefore,massBefore,True.intro⟩
  | cons g L ih =>
    have hs := scales g List.mem_cons_self
    let X := busyForest bill threshold
    have count := busyForest_count bill threshold
    have rcap : r≤d := by have e := past.stepCount; omega
    have priorBound := Nat.le_trans massBefore (Nat.mul_le_mul_right maxSize rcap)
    have limits := Nat.le_of_mul_le_mul_left (Nat.le_trans count (Nat.le_trans priorBound ratio)) positive
    have extraRoom : 1+M.donorBanCap+X.length+q/1000+b+2+
        max (M.donorThreshold+b) M.panelDegree+2*M.panelDegree≤W.length := by
      change X.length≤allowance at limits
      omega
    obtain ⟨A,next,same,booked,avoid⟩ := IterationStock.step_masked M past Klarge distinct inside X extraRoom hs.1 hs.2.1
    let fresh := tipCharge A.embedding W
    have newMass : mass (fresh++bill) Prod.snd≤(r+1)*maxSize := by
      rw [mass_append_exact,Nat.succ_mul,Nat.add_comm (r*maxSize)]
      exact Nat.add_le_add (Nat.le_trans (tipCharge_mass A.embedding W hs.2.2.1) hs.2.2.2.1) massBefore
    have only (u) (um : u∈(F g.id).coreLabels) (atW : A.embedding.image u∈W) :
        A.embedding.image u∉X := by
      have live := (g.source.core_live u).mpr um
      rcases g.source.center_or_donor u live with left|right|center|donor
      · subst u
        exact False.elim (M.separated _ atW (A.guardLeft.symm ▸ inside List.mem_cons_self))
      · subst u
        exact False.elim (M.separated _ atW (A.guardRight.symm ▸ inside
          (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact False.elim (M.separated _ atW (A.centerLocations u center))
      · exact avoid u donor
    have nextLoad := tipCharge_advance A.embedding W bill threshold bump
      (fun u h => (g.source.core_live u).mpr h) loadBefore (fun u _ _ => hs.2.2.2.2 u) only
    obtain ⟨endState,tail,loads,massEnd,exactTail⟩ := ih next (fresh++bill) newMass nextLoad
      (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).2
      (fun _ h => inside (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      (fun t hm => scales t (List.mem_cons_of_mem _ hm))
    exact ⟨endState,.more past A next same endState tail,
      by simpa only [ClosedTransfers.newTipCharge,List.append_assoc] using loads,
      by simpa only [ClosedTransfers.newTipCharge,List.append_assoc] using massEnd,⟨booked,exactTail⟩⟩

theorem run_closed_ledger_tips (Klarge : 3000000000000≤K)
    (L : List (ClosedGuest F q K n b)) {r : Nat}
    (past : IterationStock M L r) (bill : List (Fin w×Nat))
    (threshold bump maxSize allowance : Nat)
    (positive : 0<threshold)
    (ratio : d*maxSize≤threshold*allowance)
    (room : 1+M.donorBanCap+allowance+q/1000+b+2+
      max (M.donorThreshold+b) M.panelDegree+2*M.panelDegree≤W.length)
    (massBefore : mass bill Prod.snd≤r*maxSize)
    (loadBefore : ∀ y,forestLoad bill y≤threshold+bump)
    (distinct : (pairHeads (roundArcs L)).Nodup)
    (inside : pairHeads (roundArcs L)⊆Q)
    (scales : ∀ g∈L,(F g.id).coreLabels.length≤b ∧ (F g.id).coreGraph.edges.length≤b ∧
      2≤(F g.id).size ∧ (F g.id).size≤maxSize ∧ ∀ u,tipCount (F g.id) u≤bump) :
    ∃ last : IterationStock M ([] : List (ClosedGuest F q K n b)) d,
    ∃ R : ClosedTransfers M past last,
      (∀ y,forestLoad (R.newTipCharge M++bill) y≤threshold+bump) ∧
      mass (R.newTipCharge M++bill) Prod.snd≤d*maxSize := by
  obtain ⟨last,trace,load,used,_⟩ := run_closed_ledger_exact_book M Klarge L past bill threshold bump
    maxSize allowance positive ratio room massBefore loadBefore distinct inside scales
  exact ⟨last,trace,load,used⟩

end BHPT.SmallCore.Assisted
