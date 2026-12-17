module
public import BHPT.PathCaseASpurDegree

@[expose] public section

/-! The unchanged ordinary edges and the uniform marked edges are
counted in one local signed degree. Primary-port charge stays in the
invoice, and any additional ports can only add nonnegative degree. -/
namespace BHPT.AtomPrep.SpurChain
open Coins Nibble Binary BulkPattern PinMerge
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}
    {R : RootedBulk S} (U : SpurChain R) (B : TrialBounds E p)

def p1Marginal (y : Fin v) (x : Fin S.free) : Rat :=
  if U.marked x.val then 1 else R.firstMass B y x

def p1Flux (y : Fin v) (t : LocalEdge S) : Rat :=
  freeCharge S (U.p1Marginal B y) t.low + freeCharge S (U.p1Marginal B y) t.high

theorem p1_flux_internal (y : Fin v) (t : LocalEdge S) (m : t∈S.inside) :
    U.p1Flux B y t =
      if U.marked t.low.val then 1+R.firstMass B y ⟨t.high.val,of_decide_eq_true (List.mem_filter.mp m).2⟩
      else E.first y+E.second y := by
  obtain ⟨em,h⟩ := List.mem_filter.mp m
  have hi : t.high.val<S.free := of_decide_eq_true h
  have lo : t.low.val<S.free := Nat.lt_trans t.property hi
  have clear := U.clear_parent t em hi
  unfold p1Flux freeCharge
  rw [dite_eq_left lo,dite_eq_left hi]
  dsimp only [p1Marginal]
  rw [clear]
  by_cases hit : U.marked t.low.val=true
  · simp [hit]
  · simp only [hit,ite_false,Bool.false_eq_true]
    exact R.internal_flux B y t m |>.trans (by rfl) |> fun k => by
      simpa only [RootedBulk.ordinaryFlux,freeCharge,dite_eq_left lo,dite_eq_left hi] using k

theorem p1_flux_boundary (y : Fin v) (inc : S.freeIncident) (i : Fin S.fixed) :
    (if i.val=R.primary then E.second y else 0)≤U.p1Flux B y (R.exterior i) := by
  obtain ⟨m,h,_⟩ := R.exterior_spec i
  have free := edge_free inc _ m
  unfold p1Flux freeCharge
  rw [dite_eq_left free,dite_eq_right (R.external i),Rat.add_zero]
  split
  next e =>
    have eh : (R.exterior i).high.val=S.free+R.primary := by rw [h,e]
    have top := R.first_alternates B _ m eh (by omega)
    have top' : (R.exterior i).low.val+1=S.free := R.root _ m eh
    have mark := U.primary (Nat.zero_lt_of_lt i.isLt) _ top'
    unfold p1Marginal RootedBulk.firstMass
    rw [mark]
    simp only [Bool.false_eq_true,ite_false,top]
    exact Rat.le_refl
  unfold p1Marginal
  split
  · decide
  · exact Rat.le_of_lt ((E.orient _).first_pos _)

theorem degree_flux_exact (y : Fin v) :
    U.degreeMass B y=(S.graph.edges.map (U.p1Flux B y)).sum := by
  unfold degreeMass p1Flux
  rw [←weighted_free_degree S (U.p1Marginal B y)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [U.scaled_marginal B]
  rfl

def p1InsideFlux (y : Fin v) (t : LocalEdge S) :=
  if m : t.high.val<S.free then
    if U.marked t.low.val then 1+R.firstMass B y ⟨t.high.val,m⟩ else E.first y+E.second y
  else 0

/-- Summing actual per-edge fluxes gives the internal P1 expression
plus its real primary contact. Secondary adjacencies can only add
nonnegative flux, and can be treated as an explicit separate bill. -/
theorem p1_ordinary_flux_floor (y : Fin v) (inc : S.freeIncident) :
    (S.inside.map (U.p1InsideFlux B y)).sum +
      (if 0<S.fixed then E.first y+E.second y else 0)≤
      U.degreeMass B y+(if 0<S.fixed then E.first y else 0) := by
  rw [U.degree_flux_exact B,R.full_sum]
  have inside : (S.inside.map (U.p1Flux B y)).sum=(S.inside.map (U.p1InsideFlux B y)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [U.p1_flux_internal B y t ht,p1InsideFlux,dite_eq_left (of_decide_eq_true (List.mem_filter.mp ht).2)]
  rw [inside]
  have e := rat_sum_map_le (List.finRange S.fixed)
    (fun i => if i.val=R.primary then E.second y else 0) (fun i => U.p1Flux B y (R.exterior i))
    (fun i _ => U.p1_flux_boundary B y inc i)
  by_cases h : 0<S.fixed
  · have h' := AtomDecomposition.Lens.one_site _ (List.nodup_finRange _)
      (List.mem_finRange (R.primaryIndex h)) (fun _ => E.second y)
    simp only [Fin.ext_iff,RootedBulk.primaryIndex] at h'
    rw [h'] at e
    simp only [h,ite_true]
    grind
  · have q (i : Fin S.fixed) : i.val≠R.primary := by omega
    simp only [q,ite_false,rat_sum_const,Rat.mul_zero] at e
    simp only [h,ite_false]
    grind

end BHPT.AtomPrep.SpurChain
