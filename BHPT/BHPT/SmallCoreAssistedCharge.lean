module
public import BHPT.SmallCoreAssistedDonor

@[expose] public section

namespace BHPT.SmallCore.Assisted

/-- Record reservations at the actual opposite endpoint. Edges wholly
inside Q may appear twice here, but neither appearance charges a donor
outside Q; the total directed cost is exactly the sum of incidences
at Q. -/
def incidenceRows (E : List (Edge w)) (Q : List (Fin w)) : List (Fin w×Nat) :=
  E.flatMap (fun e =>
    (if e.low∈Q then [(e.high,1)] else [])++(if e.high∈Q then [(e.low,1)] else []))

theorem incidence_rows_append (E F : List (Edge w)) (Q : List (Fin w)) :
    incidenceRows (E++F) Q=incidenceRows E Q++incidenceRows F Q := by
  simp [incidenceRows]

private theorem mass_app (L M : List α) (f : α→Nat) :
    mass (L++M) f=mass L f+mass M f := by
  induction L with
  | nil => simp [mass]
  | cons a l ih =>
    change f a+mass (l++M) f=f a+mass l f+mass M f
    rw [ih]
    omega

theorem incidence_into (E : List (Edge w)) (Q : List (Fin w)) (a : Fin w) :
    forestLoad (incidenceRows E Q) a=(targetsInto E Q a).length := by
  induction E with
  | nil => rfl
  | cons e L ih =>
    have add :
        incidenceRows (e::L) Q=incidenceRows [e] Q++incidenceRows L Q := by
      exact incidence_rows_append [e] L Q
    have eAdd : targetsInto (e::L) Q a=targetsInto [e] Q a++targetsInto L Q a := by
      exact target_into_append [e] L Q a
    have sole : forestLoad (incidenceRows [e] Q) a=(targetsInto [e] Q a).length := by
      have ne : e.low≠e.high := e.low_ne_high
      by_cases lo : a=e.low <;> by_cases hi : a=e.high
      · exact False.elim (ne (lo.symm.trans hi))
      · subst a
        by_cases h : e.high∈Q <;> by_cases h₀ : e.low∈Q <;>
          simp [incidenceRows,targetsInto,debitTargets,forestLoad,mass,other,ne,ne.symm,h,h₀]
      · subst a
        by_cases h : e.low∈Q <;> by_cases h₀ : e.high∈Q <;>
          simp [incidenceRows,targetsInto,debitTargets,forestLoad,mass,other,ne,ne.symm,h,h₀]
      · by_cases h : e.low∈Q <;> by_cases h₀ : e.high∈Q <;>
          simp [incidenceRows,targetsInto,debitTargets,forestLoad,mass,lo,hi,Ne.symm,h,h₀]
    rw [add,eAdd,List.length_append,←ih,←sole]
    exact mass_app _ _ _

private theorem rows_length (E : List (Edge w)) (Q : List (Fin w)) :
    (incidenceRows E Q).length=mass E (fun e =>
      (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0)) := by
  induction E with
  | nil => rfl
  | cons e L ih =>
    let f (r : Edge w) := (if r.low∈Q then 1 else 0)+(if r.high∈Q then 1 else 0)
    change ((_++_)++incidenceRows L Q).length = f e+mass L f
    simp only [List.length_append,ih]
    change ((_ : List (Fin w×Nat)).length+_)+mass L f=f e+mass L f
    by_cases ep : e.low∈Q <;> by_cases eq : e.high∈Q <;> simp [ep,eq,f]

/-- For the charging proof we count the sum of eligible original-core
incidences at the Q endpoints. No booked donor contact is admitted
without an actual earlier edge. -/
theorem donor_busy_true (E : List (Edge w)) (Q : List (Fin w)) (threshold : Nat) :
    threshold*(busyForest (incidenceRows E Q) threshold).length≤
      mass E (fun e => (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0)) := by
  have h := busyForest_count (incidenceRows E Q) threshold
  have units : ∀ r∈incidenceRows E Q,r.2=1 := by
    intro r rm
    obtain ⟨e,_,hit⟩ := List.mem_flatMap.mp rm
    change r∈(if e.low∈Q then [(e.high,1)] else [])++(if e.high∈Q then [(e.low,1)] else []) at hit
    by_cases a : e.low∈Q <;> by_cases b : e.high∈Q <;>
      simp [a,b] at hit <;> grind
  have e : mass (incidenceRows E Q) Prod.snd=(incidenceRows E Q).length := by
    change ((incidenceRows E Q).map Prod.snd).sum=_
    rw [List.map_congr_left units]
    simpa [mass] using (mass_const (incidenceRows E Q) 1)
  rwa [e,rows_length] at h

/-- After reserving all future Q-adjacencies of a new donor, the exact
load cannot exceed threshold plus the actual worst insertion. -/
theorem incidence_insert_bound (E F : List (Edge w)) (Q : List (Fin w)) (a : Fin w)
    (threshold bump : Nat)
    (old : ∀ x,(targetsInto E Q x).length≤threshold+bump)
    (okay : a∉busyForest (incidenceRows E Q) threshold)
    (only : ∀ x≠a,(targetsInto F Q x).length=0)
    (adds : (targetsInto F Q a).length≤bump) :
    ∀ x,(targetsInto (E++F) Q x).length≤threshold+bump := by
  intro x
  rw [target_into_append,List.length_append]
  by_cases same : x=a
  · subst x
    have lt : (targetsInto E Q a).length<threshold := by
      apply Nat.lt_of_not_ge
      intro heavy
      apply okay
      exact List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true
        (show threshold≤forestLoad (incidenceRows E Q) a from incidence_into E Q a ▸ heavy)⟩
    omega
  · have no := only x same
    have hx := old x
    omega

end BHPT.SmallCore.Assisted
