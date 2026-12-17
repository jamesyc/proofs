module
public import BHPT.InfluenceBudget

@[expose] public section

namespace BHPT.TerminalMoments

open Coins Binary
variable {v g : Nat} {y x : Fin v} {i : Fin g}

def witnessWidth (y : Fin v) (i : Fin g) (x : Fin v) (W : Rat) (a : Address v g) : Rat :=
  if highInfluence y i x a then ((max v g : Nat):Rat)*W else W

theorem witness_width (T : List (Candidate y i x)) (nd : (T.map Candidate.key).Nodup)
    (W : Rat) (W0 : 0≤W) (bounds : ∀ t∈T, t.weight≤W) (a : Address v g) :
    HasWidth (score (T.map Candidate.test)) a (witnessWidth y i x W a) := by
  have m : sensitivity (T.map Candidate.test) a ≤ witnessWidth y i x W a := by
    cases a with
    | inl e =>
      by_cases he : e.low=y ∨ e.high=y
      · have count := edge_capped T nd e
        have h' := Nat.le_trans count (Nat.le_max_right v g)
        have h := sensitivity_of_count T (.inl e) _ W0 bounds h'
        simpa [witnessWidth,highInfluence,relevantEdge,he] using h
      · have none : Candidate.affected (.inl e) T = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro t ht
          have h := edge_dep (TestTerm.inspects_iff.mp (List.mem_filter.mp ht).2)
          have h' : t.term.edge.low=y ∨ t.term.edge.high=y := t.sameTail.elim
            (fun q => .inl q.1) (fun q => .inr q.1)
          rw [←h] at h'
          exact he h'
        have nb : (Candidate.affected (.inl e) T).length≤1 := by rw [none]; exact Nat.zero_le _
        have h := sensitivity_of_count T (.inl e) 1 W0 bounds nb
        simpa [Rat.natCast_ofNat,witnessWidth,highInfluence,relevantEdge,relevantGuest,relevantTip,he] using h
    | inr p =>
      obtain ⟨j,z⟩ := p
      by_cases hj : j=i
      · subst j
        have hc := Nat.le_trans (cross_guest_capped T nd z) (Nat.le_max_right v g)
        have h := sensitivity_of_count T (.inr (i,z)) _ W0 bounds hc
        simpa [witnessWidth,highInfluence,relevantEdge,relevantGuest] using h
      · by_cases hz : z=x
        · subst z
          have hc := Nat.le_trans (cross_tip_capped T nd j) (Nat.le_max_left v g)
          have h := sensitivity_of_count T (.inr (j,x)) _ W0 bounds hc
          simpa [witnessWidth,highInfluence,relevantEdge,relevantTip] using h
        · have hc := ordinary_capped T nd hj hz
          have h := sensitivity_of_count T (.inr (j,z)) 1 W0 bounds hc
          simpa [Rat.natCast_ofNat,witnessWidth,highInfluence,relevantEdge,relevantGuest,relevantTip,hj,hz] using h
  intro ω
  have h := score_has_width (T.map Candidate.test) a ω
  exact ⟨Rat.le_trans h.1 (Rat.add_le_add_left.mpr m),
    Rat.le_trans h.2 (Rat.add_le_add_left.mpr m)⟩

private theorem sum_dual (L : List α) (p : α→Bool) (a b : Rat) :
    (L.map fun x => if p x then a else b).sum =
      ((count L p):Rat)*a+((count L (fun x => !p x)):Rat)*b := by
  induction L with
  | nil =>
    change 0=(0:Rat)*a+0*b
    grind
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,ih,cons_count,cons_count]
    cases p x <;> simp [Rat.natCast_add] <;> grind

theorem witness_variance_shape (L : List (Address v g)) (nd : L.Nodup)
    (y : Fin v) (i : Fin g) (x : Fin v) (W scale : Rat) (W0 : 0≤W) (s0 : 0≤scale) :
    (L.map fun a => 2*(scale*witnessWidth y i x W a)*(scale*witnessWidth y i x W a)).sum ≤
      ((2*v+g:Nat):Rat)*(2*(scale*((max v g:Nat):Rat)*W)*(scale*((max v g:Nat):Rat)*W)) +
        (L.length:Rat)*(2*(scale*W)*(scale*W)) := by
  let K := highInfluence y i x
  let large := 2*(scale*((max v g:Nat):Rat)*W)*(scale*((max v g:Nat):Rat)*W)
  let small := 2*(scale*W)*(scale*W)
  have e : L.map (fun a => 2*(scale*witnessWidth y i x W a)*(scale*witnessWidth y i x W a)) =
      L.map (fun a => if K a then large else small) := by
    apply List.map_congr_left
    intro a _
    change 2*(scale*(if K a then ((max v g:Nat):Rat)*W else W))*
      (scale*(if K a then ((max v g:Nat):Rat)*W else W))=_
    cases K a <;> simp [large,small,Rat.mul_assoc]
  rw [e,sum_dual]
  have hp := high_influence_count L nd y i x
  have hq : count L (fun a => !K a)≤L.length := List.length_filter_le ..
  have l0 : 0≤scale*((max v g:Nat):Rat)*W :=
    Rat.mul_nonneg (Rat.mul_nonneg s0 Rat.natCast_nonneg) W0
  have r0 : 0≤scale*W := Rat.mul_nonneg s0 W0
  have la : 0≤large := Rat.mul_nonneg (Rat.mul_nonneg (by decide) l0) l0
  have sm : 0≤small := Rat.mul_nonneg (Rat.mul_nonneg (by decide) r0) r0
  exact rat_add_le (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hp) la)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hq) sm)

end BHPT.TerminalMoments
