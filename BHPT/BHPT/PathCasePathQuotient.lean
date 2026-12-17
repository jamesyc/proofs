module
public import BHPT.PathCasePathTables

@[expose] public section

/-! Quantified uniform probability of actual fixed-address tuples,
from finite branch counts. The only local price assumptions concern
one next vertex at a time; no completed-map law is assumed. -/

namespace BHPT.PathCase.PathEnumeration.Schedule

variable {u v : Nat} {F : Graph u} {G : Graph v} {W : Fin u→List (Fin v)}

structure Pricing (T : Schedule F G W) (w : Fin u→Rat) (d : Edge u→Rat)
    (l h : Rat) : Prop where
  nonnegative : ∀ a P,0≤price F w d a P
  lowerFactor : 0≤l
  upperFactor : 0≤h
  ready : ∃ ok : List (Fin u)→List (Fin u×Fin v)→Prop, ok T.next T.fixed ∧
    (∀ a A P,ok (a::A) P → ∀ x∈legalChoices F G W a P,ok A ((a,x)::P)) ∧
    (∀ a A P,ok (a::A) P →
      l*price F w d a (P.map Prod.fst)≤((legalChoices F G W a P).length:Rat) ∧
      ((legalChoices F G W a P).length:Rat)≤h*price F w d a (P.map Prod.fst))

theorem Pricing.estimate {T : Schedule F G W} {w d l h}
    (C : Pricing T w d l h) :
    l^T.next.length * model (price F w d) T.next (T.fixed.map Prod.fst) ≤
      (T.table.length:Rat) ∧
    (T.table.length:Rat) ≤
      h^T.next.length * model (price F w d) T.next (T.fixed.map Prod.fst) := by
  obtain ⟨ok,init,next,step⟩ := C.ready
  have lower (a : Fin u) (P : List (Fin u)) : 0≤l*price F w d a P :=
    Rat.mul_nonneg C.lowerFactor (C.nonnegative a P)
  have upper (a : Fin u) (P : List (Fin u)) : 0≤h*price F w d a P :=
    Rat.mul_nonneg C.upperFactor (C.nonnegative a P)
  rw [T.table_length]
  exact (by
    simpa only [trails,scale_model] using
      (bounds (legalChoices F G W) (fun a P => l*price F w d a P)
        (fun a P => h*price F w d a P) ok lower upper next step T.next T.fixed init))

private theorem ratio_le (a A b B : Rat) (B0 : 0<B) (d : B≤b)
    (n : a≤A) (A0 : 0≤A) : a/b≤A/B := by
  have b0 : 0<b := by grind
  have h := Rat.mul_le_mul_of_nonneg_left d
    (Rat.mul_nonneg A0 (Rat.le_of_lt (Rat.inv_pos.mpr B0)))
  apply Rat.le_of_mul_le_mul_right _ b0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt b0)]
  change (A/B)*B≤(A/B)*b at h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt B0)] at h
  exact Rat.le_trans n h

noncomputable def uniform (T : Schedule F G W) (b : Edge.Embedding u v→Bool) : Rat :=
  ((T.table.countP b:Nat):Rat)/(T.table.length:Rat)

/-- Fixed-row conditioned predictions are real ratios, with exactly
one factor per new pool and per newly forced edge. Separate low and
high prices allow the caller to keep the precise finite exponent. -/
theorem uniform_projection (T S : Schedule F G W)
    (P : List (Fin u×Fin v)) (frozen : S.fixed = P++T.fixed)
    (reorder : T.next.Perm (S.next++P.map Prod.fst))
    (nd : ∀ a,(W a).Nodup) (w : Fin u→Rat) (d : Edge u→Rat) (l h : Rat)
    (A : Pricing T w d l h) (B : Pricing S w d l h)
    (nonempty : 0 < l^T.next.length *
      model (price F w d) T.next (T.fixed.map Prod.fst))
    (positive : 0 < l^S.next.length *
      model (price F w d) S.next (S.fixed.map Prod.fst)) :
    (l^S.next.length *
      model (price F w d) S.next (S.fixed.map Prod.fst)) /
    (h^T.next.length *
      (model (price F w d) S.next (S.fixed.map Prod.fst) *
        ((P.map fun e => w e.1).prod * ((exposed F (P.map Prod.fst) (T.fixed.map Prod.fst)).map d).prod))) ≤
      T.uniform (fun E => P.all fun p => decide (E.toFun p.1=p.2)) ∧
    T.uniform (fun E => P.all fun p => decide (E.toFun p.1=p.2)) ≤
    (h^S.next.length *
      model (price F w d) S.next (S.fixed.map Prod.fst)) /
    (l^T.next.length *
      (model (price F w d) S.next (S.fixed.map Prod.fst) *
        ((P.map fun e => w e.1).prod * ((exposed F (P.map Prod.fst) (T.fixed.map Prod.fst)).map d).prod))) := by
  have e := (T.projection S P frozen nd).length_eq
  rw [←List.countP_eq_length_filter] at e
  have a := A.estimate
  have b := B.estimate
  have en : model (price F w d) T.next (T.fixed.map Prod.fst) =
      model (price F w d) S.next (S.fixed.map Prod.fst) *
        ((P.map fun e => w e.1).prod * ((exposed F (P.map Prod.fst) (T.fixed.map Prod.fst)).map d).prod) := by
    rw [model_factor_perm F w d (T.fixed.map Prod.fst) reorder,model_factor,frozen,List.map_append,
      List.map_map]
    rfl
  unfold uniform
  rw [←e,←en]
  have v0 : 0<(T.table.length:Rat) := by have h := a.1; grind
  have u0 : 0 ≤ (S.table.length:Rat) := Rat.natCast_nonneg
  have d0 : 0 ≤ h^S.next.length * model (price F w d) S.next (S.fixed.map Prod.fst) := by
    have h := Rat.le_trans b.1 b.2
    grind
  exact ⟨ratio_le _ _ _ _ v0 a.2 b.1 u0,ratio_le _ _ _ _ nonempty a.1 b.2 d0⟩

end BHPT.PathCase.PathEnumeration.Schedule
