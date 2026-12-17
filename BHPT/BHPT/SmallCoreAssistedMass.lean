module
public import BHPT.SmallCoreAssistedResidual
public import BHPT.SmallCoreSlotJoin

@[expose] public section

/-! Count the actual host residual and prove its physical support.
The paper's .359375 p² budget is retained as an integer inequality. -/
namespace BHPT.SmallCore

theorem cliqueZone_twice (P : List (Fin w)) (nd : P.Nodup) :
    2*(cliqueZone P).edges.length=P.length*(P.length-1) := by
  have bill := Graph.degree_sum (cliqueZone P) P nd (fun e he =>
    ((Edge.graphComplete w).mem_induce P e).mp he |>.2)
  rw [List.map_congr_left (g := fun _ => P.length-1)
    (fun x hx => by have h := cliqueZone_degree P nd hx; omega),
    DegreeLedger.sum_map_const,Nat.mul_comm (P.length-1)] at bill
  exact bill.symm

theorem cliqueZone_le_append (P C : List (Fin w)) :
    (cliqueZone P).edges⊆(cliqueZone (P++C)).edges := by
  intro e he
  obtain ⟨h,l,r⟩ := ((Edge.graphComplete w).mem_induce P e).mp he
  exact ((Edge.graphComplete w).mem_induce (P++C) e).mpr
    ⟨h,List.mem_append_left C l,List.mem_append_left C r⟩

theorem cliqueZone_le_cut (P C : List (Fin w)) (nd : (P++C).Nodup) :
    (cliqueZone P).edges⊆(cutZone P C).edges := by
  intro e he
  refine mem_debitForest.mpr ⟨cliqueZone_le_append P C he,fun h => ?_⟩
  have left := ((Edge.graphComplete w).mem_induce P e).mp he
  have right := ((Edge.graphComplete w).mem_induce C e).mp h
  exact (List.nodup_append.mp nd).2.2 e.low left.2.1 e.low right.2.1 rfl

theorem AssistedPayments.residual_mass {base : Graph w} {covered : List (Fin w)} {d cap : Nat}
    (A : AssistedPayments base covered d cap) (P : List (Fin w)) (nd : P.Nodup)
    (sub : (cliqueZone P).edges⊆base.edges) :
    P.length*(P.length-1)≤2*(A.residual.edges.length+d*cap) := by
  have baseL := (cliqueZone P).nodup.length_le_of_subset sub
  have ticket := debitForest_length _ A.paid A.disjoint A.physical
  have spent := A.total_credit
  have c := cliqueZone_twice P nd
  change A.residual.edges.length+A.paid.length=base.edges.length at ticket
  omega

theorem AssistedPayments.residual_many {base : Graph w} {covered : List (Fin w)}
    (P C : List (Fin w)) (nd : (P++C).Nodup)
    (A : AssistedPayments base covered C.length (P++C).length)
    (sub : (cliqueZone P).edges⊆base.edges)
    (ratio : 8*C.length≤P.length) (large : 100≤P.length) :
    P.length*(P.length/3+1)<A.residual.edges.length := by
  let p := P.length
  let d := C.length
  let q := (P++C).length
  let E := A.residual.edges.length
  have sep : q=p+d := List.length_append ..
  change 8*d≤p at ratio
  change 100≤p at large
  have mq : 8*q≤9*p := by omega
  have bill := A.residual_mass P (List.nodup_append.mp nd).1 sub
  change p*(p-1)≤2*(E+d*q) at bill
  have cross := Nat.mul_le_mul ratio mq
  have expanded : (8*d)*(8*q)=64*(d*q) := by ac_rfl
  have right : p*(9*p)=9*(p*p) := by ac_rfl
  rw [expanded,right] at cross
  have prev : p*(p-1)+p=p*p := by
    have eq : (p-1).succ=p := by omega
    rw [← Nat.mul_succ,eq]
  have slope := Nat.mul_le_mul_left p large
  have calc₁ : 23*(p*p)≤64*E+32*p := by
    have h := Nat.mul_le_mul_left 32 bill
    rw [← Nat.mul_assoc 32 2] at h
    change 32*(p*(p-1)) ≤ 64*(E+d*q) at h
    rw [Nat.mul_add] at h
    omega
  have calc₂ : 3*(p*(p/3+1))≤p*p+3*p := by
    have lim : 3*(p/3+1)≤p+3 := by omega
    calc
      3*(p*(p/3+1)) = p*(3*(p/3+1)) := Nat.mul_left_comm ..
      _ ≤ p*(p+3) := Nat.mul_le_mul_left p lim
      _ = p*p+3*p := by rw [Nat.mul_add,Nat.mul_comm p 3]
  have enough : 3*(p*(p/3+1))<3*E := by omega
  exact Nat.lt_of_mul_lt_mul_left enough

theorem cliqueZone_support (Z : List (Fin w)) {e : Edge w} (he : e∈(cliqueZone Z).edges) :
    e.low∈Z ∧ e.high∈Z := ((Edge.graphComplete w).mem_induce Z e).mp he |>.2

theorem cutZone_support (P C : List (Fin w)) {e : Edge w} (he : e∈(cutZone P C).edges) :
    e.low∈P++C ∧ e.high∈P++C :=
  cliqueZone_support _ ((mem_debitForest.mp he).1)

/-- A physical matching uses distinct endpoints, hence at most half
the stated physical support. -/
theorem physical_row_stock {R : List (Edge w)} (rn : R.Nodup)
    (matching : SlotJoin.physicalMatching R) (Z : List (Fin w))
    (inside : ∀ e∈R,e.low∈Z ∧ e.high∈Z) :
    2*R.length≤Z.length := by
  have nd : (SlotJoin.vertices R).Nodup := by
    unfold SlotJoin.vertices
    apply List.pairwise_flatMap.mpr
    refine ⟨fun e _ => by simp [e.low_ne_high],?_⟩
    refine rn.imp_of_mem (fun {g h} hg hh ne x hx y hy eq => ?_)
    have gx : endpoint g x := by simpa [endpoint] using hx
    have hy : endpoint h x := by simpa [endpoint,eq] using hy
    exact ne (matching g hg h hh x gx hy)
  have sub : SlotJoin.vertices R⊆Z := by
    intro x hx
    obtain ⟨e,he,xe⟩ := SlotJoin.mem_vertices.mp hx
    rcases xe with rfl|rfl
    · exact (inside e he).1
    · exact (inside e he).2
  have h := nd.length_le_of_subset sub
  rwa [SlotJoin.vertices_length] at h

end BHPT.SmallCore
