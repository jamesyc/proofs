module
public import BHPT.TerminalOrdinaryFlux

@[expose] public section

namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern AtomDecomposition PinMerge
variable {v g : Nat} {p : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}

def freeCharge (S : AtomTemplate v g) (f : Fin S.free→Rat)
    (x : Fin (S.free+S.fixed)) := if h : x.val<S.free then f ⟨x.val,h⟩ else 0

theorem freeCharge_sum (S : AtomTemplate v g) (f : Fin S.free→Rat)
    (x : Fin (S.free+S.fixed)) :
    ((List.finRange S.free).map fun i =>
      if Fin.castAdd S.fixed i=x then f i else 0).sum = freeCharge S f x := by
  unfold freeCharge
  split
  next h =>
    apply Eq.trans _ (Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange ⟨x.val,h⟩) f)
    simp only [Fin.ext_iff,Fin.val_castAdd]
  next h =>
    have off (i : Fin S.free) : Fin.castAdd S.fixed i≠x := by
      intro e;rw [←e] at h;exact h i.isLt
    simp only [off,ite_false,rat_sum_const,Rat.mul_zero]

theorem weighted_free_degree (S : AtomTemplate v g) (f : Fin S.free→Rat) :
    ((List.finRange S.free).map fun i => (localDegree S i:Rat)*f i).sum=
    (S.graph.edges.map fun t => freeCharge S f t.low+freeCharge S f t.high).sum := by
  let a (i : Fin S.free) (t : LocalEdge S) := f i * indicator (Graph.incident (Fin.castAdd S.fixed i) t)
  refine Eq.trans (b:=((List.finRange S.free).map fun i => (S.graph.edges.map (a i)).sum).sum) ?_ ?_
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold a
    rw [rat_sum_map_scale,sum_indicators,Rat.mul_comm]
    rfl
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [←freeCharge_sum,←freeCharge_sum,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have ne : t.low≠t.high := fun eq => (Nat.ne_of_lt t.property) (congrArg Fin.val eq)
  unfold Graph.incident indicator
  by_cases h : Fin.castAdd S.fixed i=t.low
  · simp [h,ne,Rat.add_zero]
  by_cases k : Fin.castAdd S.fixed i=t.high <;> simp [h,k,Ne.symm ne,Rat.zero_add]

namespace RootedBulk
variable (R : RootedBulk S) (B : TrialBounds E p) (y : Fin v)

def firstMass (i : Fin S.free) := (E.orient (R.polarity B i.val)).first y

def ordinaryFlux (t : LocalEdge S) :=
  freeCharge S (R.firstMass B y) t.low + freeCharge S (R.firstMass B y) t.high

theorem internal_flux (t : LocalEdge S) (m : t∈S.inside) :
    R.ordinaryFlux B y t=E.first y+E.second y := by
  obtain ⟨mem,h⟩ := List.mem_filter.mp m
  have a : t.high.val<S.free := of_decide_eq_true h
  have b : t.low.val<S.free := Nat.lt_trans t.property a
  rw [ordinaryFlux,freeCharge,dite_eq_left b,freeCharge,dite_eq_left a,firstMass,firstMass]
  dsimp only
  rw [R.inside_alternates B t mem a]
  cases R.polarity B t.high.val
  · rfl
  · exact Rat.add_comm _ _

theorem external_flux (inc : S.freeIncident) (i : Fin S.fixed) :
    (if i.val=R.primary then E.second y else 0) ≤ R.ordinaryFlux B y (R.exterior i) := by
  obtain ⟨m,h,_⟩ := R.exterior_spec i
  rw [ordinaryFlux,freeCharge,dite_eq_left (edge_free inc _ m),freeCharge,
    dite_eq_right (R.external i),Rat.add_zero,firstMass]
  split
  next e =>
    rw [R.first_alternates B _ m (by rw [h,e]) (by omega)]
    exact Rat.le_refl
  exact Rat.le_of_lt ((E.orient _).first_pos _)

theorem boundary_flux (inc : S.freeIncident) :
    (if 0<S.fixed then E.second y else 0) ≤
      ((List.finRange S.fixed).map fun i => R.ordinaryFlux B y (R.exterior i)).sum := by
  refine Rat.le_trans ?_ (rat_sum_map_le (List.finRange S.fixed)
    (fun i => if i.val=R.primary then E.second y else 0)
    (fun i => R.ordinaryFlux B y (R.exterior i)) (fun i _ => R.external_flux B y inc i))
  by_cases h : 0<S.fixed
  · have e := Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange (R.primaryIndex h))
      (fun _ => E.second y)
    simp only [Fin.ext_iff,primaryIndex] at e
    rw [ite_eq_left h,e]
    exact Rat.le_refl
  have q (i : Fin S.fixed) : i.val≠R.primary := by omega
  simp only [ite_eq_right h,q,ite_false,rat_sum_const,Rat.mul_zero]
  exact Rat.le_refl

def ordinarySize := S.inside.length + (if 0<S.fixed then 1 else 0)

theorem degree_ideal (inc : S.freeIncident) (q : Fin v→Rat)
    (sym : ∀ z,E.joint (y,z)+E.joint (z,y)=2*q z) :
    (ordinarySize (S:=S):Rat) * (2*anchorSum q) ≤
      (v:Rat) * (((List.finRange S.free).map fun i =>
        (localDegree S i:Rat)*R.firstMass B y i).sum + (if 0<S.fixed then E.first y else 0)) := by
  rw [weighted_free_degree]
  change _ ≤ (v:Rat)*((S.graph.edges.map (R.ordinaryFlux B y)).sum+(if 0<S.fixed then E.first y else 0))
  rw [R.full_sum (R.ordinaryFlux B y),
    List.map_congr_left (fun t m => R.internal_flux B y t m),rat_sum_const]
  have h := marginal_flux E y q sym false
  change (v:Rat)*(E.first y+E.second y)=_ at h
  rw [←h]
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr (R.boundary_flux B y inc))) Rat.natCast_nonneg)
  unfold ordinarySize
  by_cases a : 0<S.fixed <;> simp only [a,ite_true,ite_false,Rat.natCast_add,Rat.natCast_ofNat] <;> grind
end RootedBulk
end BHPT.AtomPrep
