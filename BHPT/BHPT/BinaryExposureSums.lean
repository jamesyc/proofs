module
public import BHPT.BinaryExposureMoments
public import BHPT.NibbleWatchFactory

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {v g : Nat}

def directedWeight (edgeProb : Edge v→Rat) (ρ : Rat) (t : Term v g) (ω : Address v g→Bool) : Rat :=
  t.normalized edgeProb ρ*indicator (takes t.assignmentBits ω)

def preDirectionWeight (edgeProb : Edge v→Rat) (ρ : Rat) (t : Term v g) (ω : Address v g→Bool) : Rat :=
  t.normalized edgeProb ρ*indicator (takes t.slotBits ω)

def exposedSlotWeight (edgeProb : Edge v→Rat) (ρ : Rat) (t : Term v g) (ω : Address v g→Bool) : Rat :=
  t.normalized edgeProb ρ*indicator (takes t.dirBits ω)

theorem assigned_sum_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (A : List (Address v g)) (nd : A.Nodup) (T : List (Term v g))
    (hu : 1-ρ≠0) (bounds : ∀ t∈T,t.dirProb edgeProb≠0 ∧ t.assignmentBits.map Prod.fst⊆A) :
    expectation (law edgeProb ρ) A (fun ω => (T.map fun t => directedWeight edgeProb ρ t ω).sum) =
      (T.map Term.nativeMass).sum := by
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact assignment_mean edgeProb ρ A nd t (bounds t ht).2 (bounds t ht).1 hu

theorem preDirection_sum_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (A : List (Address v g)) (nd : A.Nodup) (T : List (Term v g))
    (hu : 1-ρ≠0) (bounds : ∀ t∈T,t.dirProb edgeProb≠0 ∧ t.slotBits.map Prod.fst⊆A) :
    expectation (law edgeProb ρ) A (fun ω => (T.map fun t => preDirectionWeight edgeProb ρ t ω).sum) =
      (T.map fun t => t.nativeMass/t.dirProb edgeProb).sum := by
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact directional_mass_mean edgeProb ρ A nd t (bounds t ht).2 (bounds t ht).1 hu

theorem exposedSlot_sum_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (A : List (Address v g)) (nd : A.Nodup) (T : List (Term v g))
    (hu : 1-ρ≠0) (bounds : ∀ t∈T,t.dirProb edgeProb≠0 ∧ t.dirBits.map Prod.fst⊆A) :
    expectation (law edgeProb ρ) A (fun ω => (T.map fun t => exposedSlotWeight edgeProb ρ t ω).sum) =
      (T.map fun t => t.nativeMass/(1-ρ)).sum := by
  rw [expectation_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact slot_mass_mean edgeProb ρ A nd t (bounds t ht).2 (bounds t ht).1 hu

/-- Physical edge normalization can be tested in both directions in
advance. All participating guest summands use the same directional
probability, so the expected count equals the undirected edge mass. -/
theorem same_direction_mean (edgeProb : Edge v→Rat) (ρ : Rat)
    (A : List (Address v g)) (nd : A.Nodup) (T : List (Term v g)) (b total : Rat)
    (b0 : 0<b) (R0 : 0<total) (hu : 1-ρ≠0)
    (a : ∀ t∈T,t.dirProb edgeProb=b/total ∧ t.slotBits.map Prod.fst⊆A)
    (sum : (T.map Term.nativeMass).sum=b) :
    expectation (law edgeProb ρ) A (fun ω => (T.map fun t => preDirectionWeight edgeProb ρ t ω).sum)=total := by
  have pos : 0<b/total := Rat.mul_pos b0 (Rat.inv_pos.mpr R0)
  rw [preDirection_sum_mean edgeProb ρ A nd T hu (fun t ht => ⟨(a t ht).1 ▸ Rat.ne_of_gt pos,(a t ht).2⟩)]
  have e : (T.map fun t => t.nativeMass/t.dirProb edgeProb).sum =
      (T.map fun t => (b/total)⁻¹*t.nativeMass).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [(a t ht).1,Rat.div_def,Rat.mul_comm t.nativeMass]
  rw [e,rat_sum_map_scale,sum]
  have c := Rat.div_mul_cancel (a := b) (Rat.ne_of_gt R0)
  have q := Rat.inv_mul_cancel (b/total) (Rat.ne_of_gt pos)
  grind

/-- A variable-size rectangle of genuine legal witnesses gives the
product cardinality lower bound without an independence assumption
between different witnesses. -/
theorem witness_mass_rectangle (J : List α) (Z : α→List (Term v g)) (m : Nat)
    (w ρ : Rat) (w0 : 0≤w)
    (Jsize : m≤J.length) (Zsize : ∀ j∈J,m≤(Z j).length)
    (native : ∀ j∈J,∀ t∈Z j,w≤t.nativeMass) :
    (m:Rat)*(m:Rat)*w*ρ*ρ≤
      ((J.flatMap Z).map fun t => t.nativeMass*ρ*ρ).sum := by
  have sq : 0≤ρ*ρ := by
    by_cases h : 0≤ρ
    · exact Rat.mul_nonneg h h
    · have hp : 0≤-ρ := by grind
      simpa only [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] using Rat.mul_nonneg hp hp
  have term j (hj : j∈J) : (m:Rat)*w*ρ*ρ≤((Z j).map fun t => t.nativeMass*ρ*ρ).sum := by
    have per t (ht : t∈Z j) : w*ρ*ρ≤t.nativeMass*ρ*ρ := by
      have h := Rat.mul_le_mul_of_nonneg_right (native j hj t ht) sq
      grind
    have sum := rat_sum_map_le (Z j) _ _ per
    rw [rat_sum_const] at sum
    have cmp := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Zsize j hj)) (Rat.mul_nonneg w0 sq)
    grind
  have expand (L : List α) : ((L.flatMap Z).map fun t => t.nativeMass*ρ*ρ).sum =
      (L.map fun j => ((Z j).map fun t => t.nativeMass*ρ*ρ).sum).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [expand J]
  have q := rat_sum_map_le J _ _ term
  rw [rat_sum_const] at q
  have b0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(m:Rat)) w0) sq
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr Jsize) b0
  grind

end BHPT.TerminalMoments
