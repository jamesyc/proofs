module
public import BHPT.SmallCoreVizingExtend
public import BHPT.SmallCoreForestPay
public import BHPT.AtomDecompBudget

@[expose] public section

/-! Section 3.3: debit the actual assisted systems, then prove the
degree cap on the native residual graph (not on an abstract model).
Construction of the assisted systems themselves is a separate stage. -/
namespace BHPT.SmallCore
open AtomPrep.Decomp

/-- Exact per-vertex debit, retaining all original physical edge IDs. -/
theorem debit_degree (H : Graph w) (paid : List (Edge w)) (nd : paid.Nodup)
    (inside : paid⊆H.edges) (x : Fin w) :
    (debitForest H paid).degree x+(paid.filter (Graph.incident x)).length=H.degree x := by
  let R := (debitForest H paid).edges.filter (Graph.incident x)
  let P := paid.filter (Graph.incident x)
  have rn : R.Nodup := (debitForest H paid).nodup.filter _
  have pn : P.Nodup := nd.filter _
  have new : (R++P).Nodup := List.nodup_append.mpr ⟨rn,pn,by
    intro e he f hf eF
    subst f
    exact (mem_debitForest.mp (List.mem_filter.mp he).1).2 (List.mem_filter.mp hf).1⟩
  have exact : (R++P).Perm (H.edges.filter (Graph.incident x)) := by
    apply (List.perm_ext_iff_of_nodup new (H.nodup.filter _)).mpr
    intro e
    constructor
    · intro he
      rcases List.mem_append.mp he with hr | hp
      · obtain ⟨h,z⟩ := List.mem_filter.mp hr
        exact List.mem_filter.mpr ⟨(mem_debitForest.mp h).1,z⟩
      · obtain ⟨h,z⟩ := List.mem_filter.mp hp
        exact List.mem_filter.mpr ⟨inside h,z⟩
    · intro he
      obtain ⟨h,z⟩ := List.mem_filter.mp he
      by_cases hb : e∈paid
      · exact List.mem_append_right R (List.mem_filter.mpr ⟨hb,z⟩)
      · exact List.mem_append_left P (List.mem_filter.mpr ⟨mem_debitForest.mpr ⟨h,hb⟩,z⟩)
  change R.length+P.length=(H.edges.filter (Graph.incident x)).length
  simpa only [List.length_append] using exact.length_eq

private theorem flatten_incident_count (systems : List (List (Edge w))) (x : Fin w) :
    (systems.flatten.filter (Graph.incident x)).length =
      (systems.map (fun L => (L.filter (Graph.incident x)).length)).sum := by
  induction systems with
  | nil => rfl
  | cons S L ih => rw [List.flatten_cons,List.filter_append,List.length_append,List.map_cons,List.sum_cons,ih]

/-- A physical transcript of disjoint assisted systems. Each system
covers the requested physical label panel by an actual incident edge. -/
structure AssistedPayments (base : Graph w) (covered : List (Fin w)) (d cap : Nat) where
  systems : List (List (Edge w))
  count : systems.length=d
  eachSize : ∀ L∈systems,L.length≤cap
  eachHits : ∀ L∈systems,∀ x∈covered,∃ e∈L, endpoint e x
  disjoint : systems.flatten.Nodup
  physical : systems.flatten⊆base.edges

namespace AssistedPayments
variable {base : Graph w} {covered : List (Fin w)} {d cap : Nat}
    (A : AssistedPayments base covered d cap)

abbrev paid : List (Edge w) := A.systems.flatten
abbrev residual : Graph w := debitForest base A.paid

theorem degree_credit {x : Fin w} (hx : x∈covered) :
    d≤(A.paid.filter (Graph.incident x)).length := by
  have one (L : List (Edge w)) (hL : L∈A.systems) : 0<(L.filter (Graph.incident x)).length := by
    obtain ⟨e,he,hit⟩ := A.eachHits L hL x hx
    have h : e∈L.filter (Graph.incident x) :=
      List.mem_filter.mpr ⟨he,by simpa [Graph.incident,endpoint] using hit⟩
    exact List.length_pos_iff.mpr (List.ne_nil_of_mem h)
  have terms : (A.systems.map (fun _ => (1:Nat))).sum≤
      (A.systems.map (fun L => (L.filter (Graph.incident x)).length)).sum :=
    DegreeLedger.sum_map_le _ _ _ (fun L hL => one L hL)
  rw [DegreeLedger.sum_map_const,Nat.one_mul,A.count,←flatten_incident_count] at terms
  exact terms

theorem total_credit : A.paid.length≤d*cap := by
  have h := DegreeLedger.sum_map_le A.systems List.length (fun _ => cap) A.eachSize
  rw [DegreeLedger.sum_map_const,A.count,Nat.mul_comm cap] at h
  have claim : ∀ L : List (List (Edge w)),L.flatten.length=(L.map List.length).sum := by
    intro L; induction L <;> simp [*]
  exact (claim A.systems).symm ▸ h

end AssistedPayments

def cliqueZone (Q : List (Fin w)) : Graph w := (Edge.graphComplete w).induce Q

def cutZone (P C : List (Fin w)) : Graph w :=
  debitForest (cliqueZone (P++C)) (cliqueZone C).edges

theorem filter_other_count (L : List (Fin w)) (nd : L.Nodup) {x : Fin w} (hx : x∈L) :
    (L.filter (fun y => decide (y≠x))).length+1=L.length := by
  let self := L.filter (fun y => decide (y=x))
  have sub : self⊆[x] := by
    intro y hy
    exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hy).2)
  have snd : self.Nodup := nd.filter _
  have hl := snd.length_le_of_subset sub
  simp only [List.length_singleton] at hl
  have xm : x∈self := List.mem_filter.mpr ⟨hx,decide_eq_true rfl⟩
  have lo := List.length_pos_iff.mpr (List.ne_nil_of_mem xm)
  have eq : self.length=1 := by omega
  have split := Graph.length_filter_split L (fun y => decide (y=x))
  rw [show (L.filter (fun y => decide (y=x))).length=1 from eq] at split
  have p : (fun y : Fin w => !decide (y=x)) = fun y => decide (y≠x) := by
    funext y
    by_cases h : y=x <;> simp [h]
  rw [p] at split
  omega

theorem cliqueZone_degree (Q : List (Fin w)) (nd : Q.Nodup) {x : Fin w} (hx : x∈Q) :
    (cliqueZone Q).degree x+1=Q.length := by
  let L := Q.filter (fun y => decide (y≠x))
  have cover (y : Fin w) (h : (cliqueZone Q).Adj x y) : y∈L :=
    List.mem_filter.mpr ⟨((Edge.graphComplete w).adj_induce Q).mp h |>.2.2,
      decide_eq_true ((Graph.adj_ne h).symm)⟩
  have all (y : Fin w) (hy : y∈L) : (cliqueZone Q).Adj x y := by
    obtain ⟨hm,hyx⟩ := List.mem_filter.mp hy
    exact ((Edge.graphComplete w).adj_induce Q).mpr ⟨Graph.adj_complete.mpr
      (of_decide_eq_true hyx).symm,hx,hm⟩
  have eq := Nat.le_antisymm (degree_le_cover _ _ L cover) (neighbors_le_degree _ _ L (nd.filter _) all)
  rw [eq]
  exact filter_other_count Q nd hx

theorem cliqueZone_off (Q : List (Fin w)) {x : Fin w} (hx : x∉Q) :
    (cliqueZone Q).degree x=0 := by
  have b := degree_le_cover (cliqueZone Q) x [] (fun y h =>
    False.elim (hx (((Edge.graphComplete w).adj_induce Q).mp h).2.1))
  exact Nat.le_zero.mp b

theorem cutZone_inside (P C : List (Fin w)) {x y : Fin w} (h : (cutZone P C).Adj x y) :
    x∈P++C ∧ y∈P++C ∧ (x∈C → y∉C) := by
  obtain ⟨e,he,hxy⟩ := h
  have live := mem_debitForest.mp he
  have box := ((Edge.graphComplete w).mem_induce (P++C) e).mp live.1
  rcases hxy with hxy | hxy
  · obtain ⟨rfl,rfl⟩ := hxy
    exact ⟨box.2.1,box.2.2,fun x y => live.2 (((Edge.graphComplete w).mem_induce C e).mpr ⟨box.1,x,y⟩)⟩
  · obtain ⟨rfl,rfl⟩ := hxy
    exact ⟨box.2.2,box.2.1,fun x y => live.2 (((Edge.graphComplete w).mem_induce C e).mpr ⟨box.1,y,x⟩)⟩

theorem cutZone_passive (P C : List (Fin w)) (nd : (P++C).Nodup) {x : Fin w} (hx : x∈P) :
    (cutZone P C).degree x+1≤P.length+C.length := by
  let L := (P++C).filter (fun y => decide (y≠x))
  have h := degree_le_cover (cutZone P C) x L (fun y hy =>
    List.mem_filter.mpr ⟨(cutZone_inside _ _ hy).2.1,decide_eq_true (Graph.adj_ne hy).symm⟩)
  have pay := filter_other_count (P++C) nd (List.mem_append_left C hx)
  rw [List.length_append] at pay
  change L.length+1=P.length+C.length at pay
  omega

theorem cutZone_assisted (P C : List (Fin w)) {x : Fin w} (hx : x∈C) :
    (cutZone P C).degree x≤P.length := by
  apply degree_le_cover
  intro y he
  obtain ⟨_,ys,no⟩ := cutZone_inside _ _ he
  exact (List.mem_append.mp ys).elim id (fun h => False.elim ((no hx) h))

theorem cutZone_off (P C : List (Fin w)) {x : Fin w} (hx : x∉P++C) :
    (cutZone P C).degree x=0 := by
  have h := degree_le_cover (cutZone P C) x [] (fun y hy =>
    False.elim (hx (cutZone_inside _ _ hy).1))
  exact Nat.le_zero.mp h

/-- Small remainder: each of the d systems hits every label in P∪C.
The residual graph has degree at most p−1. -/
theorem small_residual_degree (P C : List (Fin w)) (nd : (P++C).Nodup) (p0 : 0<P.length)
    (A : AssistedPayments (cliqueZone (P++C)) (P++C) C.length cap) :
    ∀ x,A.residual.degree x<P.length := by
  intro x
  have bill := debit_degree _ A.paid A.disjoint A.physical x
  change A.residual.degree x+(A.paid.filter (Graph.incident x)).length=(cliqueZone (P++C)).degree x at bill
  by_cases hx : x∈P++C
  · have old := cliqueZone_degree (P++C) nd hx
    rw [List.length_append] at old
    have pay := A.degree_credit hx
    omega
  · have old := cliqueZone_off (P++C) hx
    omega

/-- Large remainder: every passive label loses d incidences and each
assisted outside label loses its designated one. -/
theorem large_residual_degree (P C : List (Fin w)) (nd : (P++C).Nodup) (p0 : 0<P.length)
    (A : AssistedPayments (cutZone P C) P C.length cap)
    (outsidePaid : ∀ x∈C,∃ e∈A.paid,endpoint e x) :
    ∀ x,A.residual.degree x<P.length := by
  intro x
  have bill := debit_degree _ A.paid A.disjoint A.physical x
  change A.residual.degree x+(A.paid.filter (Graph.incident x)).length=(cutZone P C).degree x at bill
  by_cases hx : x∈P
  · have old := cutZone_passive P C nd hx
    have pay := A.degree_credit hx
    omega
  · by_cases hy : x∈C
    · have old := cutZone_assisted P C hy
      obtain ⟨e,he,h⟩ := outsidePaid x hy
      have he' : e∈A.paid.filter (Graph.incident x) :=
        List.mem_filter.mpr ⟨he,by simpa [Graph.incident,endpoint] using h⟩
      have pay := List.length_pos_iff.mpr (List.ne_nil_of_mem he')
      omega
    · have old := cutZone_off P C (fun h => (List.mem_append.mp h).elim hx hy)
      omega

end BHPT.SmallCore
