module
public import BHPT.CoinMarginals
public import BHPT.Model

@[expose] public section

/-! Exact first moments for the paper's simultaneous orientation and
reservation experiment. Different terms may share coins. No assumption of
independence of the witness tests is made. -/
namespace BHPT.TerminalMoments

open Coins
variable {v g : Nat}

abbrev Address (v g : Nat) := Sum (Edge v) (Fin g×Fin v)

def law (edgeProb : Edge v→Rat) (reserve : Rat) : Address v g→Rat
  | .inl e => edgeProb e
  | .inr _ => reserve

structure Term (v g : Nat) where
  edge : Edge v
  sense : Bool
  guest : Fin g
  tip : Fin v
  nativeMass : Rat

def Term.dirProb (t : Term v g) (edgeProb : Edge v→Rat) : Rat :=
  prescribedWeight (edgeProb t.edge) (some t.sense)

def Term.assignmentBits (t : Term v g) : List (Address v g×Bool) :=
  [(.inl t.edge,t.sense),(.inr (t.guest,t.tip),false)]

def Term.witnessBits (t : Term v g) (i : Fin g) (x : Fin v) : List (Address v g×Bool) :=
  t.assignmentBits++[(.inr (i,t.tip),true),(.inr (t.guest,x),true)]

def Term.normalized (t : Term v g) (edgeProb : Edge v→Rat) (ρ : Rat) : Rat :=
  t.nativeMass/(t.dirProb edgeProb*(1-ρ))

theorem assignment_addresses (t : Term v g) : (t.assignmentBits.map Prod.fst).Nodup := by
  simp [Term.assignmentBits]

theorem witness_addresses (t : Term v g) {i : Fin g} {x : Fin v}
    (hg : i≠t.guest) (hx : x≠t.tip) : ((t.witnessBits i x).map Prod.fst).Nodup := by
  simp [Term.witnessBits,Term.assignmentBits,hg,Ne.symm hg,Ne.symm hx]

theorem assignment_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (Lnd : L.Nodup) (t : Term v g)
    (support : t.assignmentBits.map Prod.fst ⊆ L)
    (hr : t.dirProb edgeProb ≠ 0) (hu : 1-ρ≠0) :
    expectation (law edgeProb ρ) L
      (fun ω => t.normalized edgeProb ρ*indicator (takes t.assignmentBits ω))
        = t.nativeMass := by
  rw [exp_scale,joint_event _ L _ Lnd (assignment_addresses t) support]
  have hb : t.dirProb edgeProb*(1-ρ)≠0 := fun h =>
    (Rat.mul_eq_zero.mp h).elim hr hu
  simpa only [Term.dirProb,Term.assignmentBits,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    law,prescribedWeight,Rat.mul_one,Term.normalized] using
      (Rat.div_mul_cancel (a := t.nativeMass) hb)

theorem witness_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (Lnd : L.Nodup) (t : Term v g)
    (i : Fin g) (x : Fin v) (hg : i≠t.guest) (hx : x≠t.tip)
    (support : (t.witnessBits i x).map Prod.fst ⊆ L)
    (hr : t.dirProb edgeProb≠0) (hu : 1-ρ≠0) :
    expectation (law edgeProb ρ) L
      (fun ω => t.normalized edgeProb ρ*indicator (takes (t.witnessBits i x) ω))
        = t.nativeMass*ρ*ρ := by
  rw [exp_scale,joint_event _ L _ Lnd (witness_addresses t hg hx) support]
  have hb : t.dirProb edgeProb*(1-ρ)≠0 := fun h =>
    (Rat.mul_eq_zero.mp h).elim hr hu
  have hW : ((t.witnessBits i x).map
      (fun z => prescribedWeight (law edgeProb ρ z.1) (some z.2))).prod =
        t.dirProb edgeProb*(1-ρ)*ρ*ρ := by
    simp only [Term.witnessBits,Term.assignmentBits,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,law,prescribedWeight,Rat.mul_one,Term.dirProb]
    grind
  rw [hW]
  have h := Rat.div_mul_cancel (a := t.nativeMass) hb
  unfold Term.normalized
  grind

/-- A native marked row can be multiplied by any additional disjoint
cylinder on the same tape. Signs of native coefficients need not agree. -/
theorem marked_assignment_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (nd : L.Nodup) (terms : List (Term v g))
    (guard : Term v g → List (Address v g × Bool)) (hu : 1-ρ≠0)
    (ok : ∀ t∈terms,
      (((t.assignmentBits ++ guard t).map Prod.fst).Nodup ∧
        (t.assignmentBits ++ guard t).map Prod.fst ⊆ L ∧ t.dirProb edgeProb≠0)) :
    expectation (law edgeProb ρ) L (fun ω => (terms.map fun t =>
      t.normalized edgeProb ρ*indicator (takes (t.assignmentBits ++ guard t) ω)).sum) =
      (terms.map fun t => t.nativeMass * ((guard t).map fun z =>
        prescribedWeight (law edgeProb ρ z.1) (some z.2)).prod).sum := by
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  obtain ⟨wNd,sub,hr⟩ := ok t ht
  rw [exp_scale,joint_event _ L _ nd wNd sub,List.map_append]
  have hb : t.dirProb edgeProb*(1-ρ)≠0 := fun h => (Rat.mul_eq_zero.mp h).elim hr hu
  have base : (t.assignmentBits.map fun z =>
      prescribedWeight (law edgeProb ρ z.1) (some z.2)).prod=t.dirProb edgeProb*(1-ρ) := by
    simp [Term.assignmentBits,Term.dirProb,law,prescribedWeight]
  simp only [Term.assignmentBits,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.prod_cons,List.prod_nil,Rat.mul_one] at base ⊢
  rw [←Rat.mul_assoc _ _ ((List.map _ (guard t)).prod),base,←Rat.mul_assoc]
  unfold Term.normalized
  rw [Rat.div_mul_cancel hb]

/-- The diagonal first-J witness needs one protected guest slot, not two.
For a term whose assigned slot is different, it contributes exactly its
signed native mass times the actual protection probability. -/
theorem diagonal_assignment_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (nd : L.Nodup) (terms : List (Term v g))
    (z : Fin v) (hu : 1-ρ≠0)
    (ok : ∀ t∈terms,z≠t.tip ∧
      (t.assignmentBits ++ [(Sum.inr (t.guest,z),true)]).map Prod.fst ⊆ L ∧
      t.dirProb edgeProb≠0) :
    expectation (law edgeProb ρ) L (fun ω => (terms.map fun t =>
      t.normalized edgeProb ρ*indicator
        (takes (t.assignmentBits ++ [(Sum.inr (t.guest,z),true)]) ω)).sum) =
      (terms.map fun t => t.nativeMass*ρ).sum := by
  have h := marked_assignment_mean edgeProb ρ L nd terms
    (fun t => [(Sum.inr (t.guest,z),true)]) hu (by
      intro t ht
      obtain ⟨hne,sub,hr⟩ := ok t ht
      exact ⟨by simp [Term.assignmentBits,Ne.symm hne],sub,hr⟩)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,
    law,prescribedWeight] using h

/-- A sum of witness tests on the same common address space has mean exactly
its native mass times the two reserved-slot probabilities. -/
theorem witness_sum (edgeProb : Edge v→Rat) (ρ : Rat)
    (L : List (Address v g)) (Lnd : L.Nodup) (terms : List (Term v g))
    (i : Fin g) (x : Fin v) (hu : 1-ρ≠0)
    (ok : ∀ t∈terms, i≠t.guest ∧ x≠t.tip ∧
      (t.witnessBits i x).map Prod.fst ⊆ L ∧ t.dirProb edgeProb≠0) :
    expectation (law edgeProb ρ) L (fun ω => (terms.map fun t =>
       t.normalized edgeProb ρ*indicator (takes (t.witnessBits i x) ω)).sum) =
      (terms.map fun t => t.nativeMass*ρ*ρ).sum := by
  have eq := marked_assignment_mean edgeProb ρ L Lnd terms
    (fun t => [(Sum.inr (i,t.tip),true),(Sum.inr (t.guest,x),true)]) hu (by
      intro t ht
      obtain ⟨hg,hx,sub,hr⟩ := ok t ht
      exact ⟨witness_addresses t hg hx,sub,hr⟩)
  simpa only [Term.witnessBits,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    prescribedWeight,law,Rat.mul_one,Rat.mul_assoc] using eq

end BHPT.TerminalMoments
