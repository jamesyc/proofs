module
public import BHPT.PathCOddHallReads

@[expose] public section

/-! Use all ordered role pairs, with a separate allowance for pairs from
the same guest. The exceptional term is a genuine 2|X|M, not a
quasirandomness claim for identical or duplicated masks. -/
namespace BHPT.PathCase.OddRow
open BHPT.SmallCore BHPT.Coins BHPT.Nibble

variable {v g : Nat} (J : OddRow g) (H : Graph v) (o : Fin v)
  (raw : Fin g→Fin v→Bool)

def HallVolume (w : Fin g→Rat) (X : List J.Role) :=
  (X.map fun a => w (J.roleGuest a)).sum

private theorem first_volume (w : Fin g→Rat) (X : List J.Role) (a : Rat)
    (h : ∀ i∈X,a*w (J.roleGuest i)≤
      ((oddNeighbors H o).countP (raw (J.roleGuest i)):Rat)) :
    a*J.HallVolume w X≤
      (X.map (ParityHall.single (fun e a => J.legal o raw a e) (oddEdges H o))).sum := by
  have e := rat_sum_map_le X (fun i => a*w (J.roleGuest i))
    (ParityHall.single (fun e a => J.legal o raw a e) (oddEdges H o))
    (fun i hi => J.single_read H o raw i ▸ h i hi)
  rw [rat_sum_map_scale] at e
  exact e

private theorem second_volume (w : Fin g→Rat) (X : List J.Role) (u cap : Rat)
    (nd : X.Nodup) (sub : X⊆J.roles)
    (w0 : ∀ i,0≤w i) (u0 : 0≤u) (cap0 : 0≤cap)
    (rawPairs : ∀ i j,i≠j→
      ((oddNeighbors H o).countP (fun x => raw i x && raw j x):Rat)≤u*w i*w j)
    (stock : ((oddNeighbors H o).length:Rat)≤cap) :
    (X.map fun a => (X.map (ParityHall.pair (fun e a => J.legal o raw a e) (oddEdges H o) a)).sum).sum
      ≤ u*J.HallVolume w X*J.HallVolume w X +(X.length:Rat)*(2*cap) := by
  let z := J.HallVolume w X
  have one (a : J.Role) :
      (X.map (ParityHall.pair (fun e a => J.legal o raw a e) (oddEdges H o) a)).sum ≤
        (u*w (J.roleGuest a))*z+2*cap := by
    have h i : ParityHall.pair (fun e a => J.legal o raw a e) (oddEdges H o) a i ≤
        (u*w (J.roleGuest a))*w (J.roleGuest i) +
          (if J.roleGuest i==J.roleGuest a then cap else 0) := by
      rw [pair_read]
      by_cases eq : J.roleGuest i=J.roleGuest a
      · simp only [beq_iff_eq.mpr eq,ite_true]
        have c : ((oddNeighbors H o).countP (fun x =>
          raw (J.roleGuest a) x && raw (J.roleGuest i) x) : Rat)≤cap :=
          Rat.le_trans (Rat.natCast_le_natCast.mpr List.countP_le_length) stock
        exact Rat.le_trans c (by
          have m := Rat.mul_nonneg (Rat.mul_nonneg u0 (w0 (J.roleGuest a))) (w0 (J.roleGuest i))
          grind)
      · rw [beq_eq_false_iff_ne.mpr eq]
        simp only [Bool.false_eq_true,ite_false,Rat.add_zero]
        exact rawPairs _ _ (Ne.symm eq)
    have obs := rat_sum_map_le X
      (ParityHall.pair (fun e a => J.legal o raw a e) (oddEdges H o) a)
      (fun i => (u*w (J.roleGuest a))*w (J.roleGuest i) +
        (if J.roleGuest i==J.roleGuest a then cap else 0))
      (fun i _ => h i)
    rw [rat_sum_map_add,rat_sum_map_scale,←sum_filter_as_ite,rat_sum_const,
      ←List.countP_eq_length_filter] at obs
    have q : ((X.countP (fun i => J.roleGuest i==J.roleGuest a)):Rat)≤2 :=
      Rat.natCast_le_natCast.mpr (J.trace_role_multiplicity X nd sub (J.roleGuest a))
    exact Rat.le_trans obs (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_right q cap0))
  have p := rat_sum_map_le X
      (fun a => (X.map (ParityHall.pair (fun e a => J.legal o raw a e) (oddEdges H o) a)).sum)
      (fun a => (u*w (J.roleGuest a))*z+2*cap) (fun a _ => one a)
  rw [rat_sum_map_add,rat_sum_const] at p
  have f (a : J.Role) : (u*w (J.roleGuest a))*z=(u*z)*w (J.roleGuest a) := by
    rw [Rat.mul_assoc,Rat.mul_comm (w _),←Rat.mul_assoc]
  rw [List.map_congr_left (fun a _ => f a),rat_sum_map_scale] at p
  exact p

/-- Quantitative Hall payment derived from physical raw degree/codegree
counts, actual sampled passing-row lower degrees, and a scalar inequality
that accounts for the equal-guest subtotal. -/
theorem pay_from_raw_rows
    (w : Fin g→Rat) (ell upper cap : Rat)
    (ell0 : 0≤ell) (upper0 : 0≤upper) (cap0 : 0≤cap) (w0 : ∀ i,0≤w i)
    (q s : Nat)
    (quota : J.anchored.length+2*J.passing.length=H.degree o)
    (reverse : ∀ e∈oddEdges H o,s≤2*J.passing.countP (fun i => raw i (other o e)))
    (s0 : s≤J.roles.length)
    (degree : ∀ i,(i∈J.anchored ∨ i∈J.passing) →
      q≤(oddNeighbors H o).countP (raw i) ∧
      ell*w i≤((oddNeighbors H o).countP (raw i):Rat))
    (rawPairs : ∀ i j,i≠j→
      ((oddNeighbors H o).countP (fun x => raw i x && raw j x):Rat)≤upper*w i*w j)
    (stock : ((oddNeighbors H o).length:Rat)≤cap)
    (strict : ∀ r : Nat,q<r → r≤J.roles.length→
      ∀ X : List J.Role, X.length=r → X.Nodup → X⊆J.roles →
        ((J.roles.length-s:Nat):Rat)*
          (upper*J.HallVolume w X*J.HallVolume w X+(X.length:Rat)*(2*cap)) <
          (ell*J.HallVolume w X)*(ell*J.HallVolume w X)) :
    Nonempty (J.OddReceipt H o raw) := by
  have member (a : J.Role) : J.roleGuest a∈J.anchored ∨ J.roleGuest a∈J.passing := by
    cases a
    · exact .inl (List.get_mem ..)
    · exact .inr (List.get_mem ..)
  have vol (X : List J.Role) : 0≤J.HallVolume w X := by
    have e := rat_sum_map_le X (fun _ => 0) (fun a => w (J.roleGuest a)) (fun a _ => w0 _)
    rw [rat_sum_const,Rat.mul_zero] at e
    exact e
  apply J.pay_from_two_sided_counts H o raw q s quota ?_ ?_
    (fun X => ell*J.HallVolume w X) (fun X =>
      upper*J.HallVolume w X*J.HallVolume w X+(X.length:Rat)*(2*cap))
    (fun X => Rat.mul_nonneg ell0 (vol X)) ?_ ?_ ?_ ?_ s0
  · intro a _
    rw [forward_read]
    exact (degree _ (member a)).1
  · intro e he
    exact Nat.le_trans (reverse e he) (J.reverse_twice_passing o raw e)
  · intro X
    exact Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg upper0 (vol X)) (vol X))
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) cap0))
  · intro X _ _ _
    exact J.first_volume H o raw w X ell (fun a _ => (degree _ (member a)).2)
  · intro X nd sub _
    exact J.second_volume H o raw w X upper cap nd sub w0 upper0 cap0 rawPairs stock
  · intro X nd sub large
    exact strict X.length large (nd.length_le_of_subset sub) X rfl nd sub

end BHPT.PathCase.OddRow
