module
public import BHPT.SmallCoreAggregateInput
public import BHPT.SmallCoreSlots

@[expose] public section

namespace BHPT.SmallCore
open Regular

variable {F : Family g} {n spare T₀ T : Nat} {ε : Rat}

namespace RawLedger

theorem sorted_pivots (C : RawLedger F n spare T₀ T ε) :
    ∀ i∈sortedMarks C.regular C.marked,
      ∃ x,GiantPivot (sort_family C.regular i) n spare x := by
  intro i hi
  exact C.pivots _ (List.mem_filter.mp hi).2

/-- Storage order is irrelevant, including arbitrary orderings of size
ties: the sorter selects its existing immutable guest IDs. -/
noncomputable def sorted_restore (C : RawLedger F n spare T₀ T ε) :
    Refinement F (Family.append (sort_family C.regular) C.ordinary) :=
  C.restore.trans ((sort_refinement C.regular).append (Refinement.refl C.ordinary))

theorem ordinary_positive (C : RawLedger F n spare T₀ T ε) (i : Fin C.ordinaryCount) :
    0 < (C.ordinary i).size := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hlen : (C.ordinary i).graph.edges.length=0 := hz
  have hempty := List.eq_nil_of_length_eq_zero hlen
  have hcore : (C.ordinary i).coreExcess=0 := by
    unfold Tree.coreExcess Tree.coreCount Graph.degree
    simp [hempty]
    have e : ((List.finRange (C.ordinary i).order).filter (fun _ => false))=[] := by
      simp [List.eq_nil_iff_forall_not_mem]
    rw [e]
    rfl
  have h := C.ordinaryCore i
  omega

/-- Exact size control of the ordinary list, with no uniform lower
edge size for its possible one short guest. -/
theorem ordinary_count (C : RawLedger F n spare T₀ T ε) (n0 : 0<n) :
    passive (totalEdges C.ordinary) n ≤ C.ordinaryCount ∧
      C.ordinaryCount ≤ 2*passive (totalEdges C.ordinary) n+1 := by
  let g := C.ordinaryCount
  let A := totalEdges C.ordinary
  let p := passive A n
  have Abound := series_le (fun i => (C.ordinary i).size) (fun _ => n) C.ordinaryFit
  rw [series_const] at Abound
  change A≤g*n at Abound
  have pay := passive_bounds A n n0
  change A≤p*n ∧ p*n<A+n at pay
  change p≤g ∧ g≤2*p+1
  constructor
  · change (A+n-1)/n≤g
    apply (Nat.div_le_iff_le_mul n0).mpr
    omega
  · by_cases g0 : 0<g
    · classical
      obtain ⟨s, hs⟩ : ∃ s : Fin g, ∀ i : Fin g, i≠s → n/2 < (C.ordinary i).size := by
        by_cases h : ∃ i : Fin g,(C.ordinary i).size≤n/2
        · obtain ⟨i,hi⟩ := h
          refine ⟨i,fun j neq => Nat.lt_of_not_ge (fun hj => neq ?_)⟩
          exact C.ordinaryShort j i hj hi
        · exact ⟨⟨0,g0⟩,fun j _ => Nat.lt_of_not_ge (fun hj => h ⟨j,hj⟩)⟩
      let f (i : Fin g) := if i=s then 0 else n
      have complement : (fun i : Fin g => f i + (if s=i then n else 0))=(fun _ => n) := by
        funext i
        by_cases h : i=s
        · subst i
          simp [f]
        · have hn : s≠i := Ne.symm h
          simp [f,h,hn]
      have mass := congrArg Series complement
      rw [series_add,series_point,series_const] at mass
      have lower := series_le f (fun i => 2*(C.ordinary i).size) (by
        intro i
        by_cases h : i=s
        · simp [f,h]
        · have z := hs i h
          dsimp only [f]
          rw [ite_eq_right h]
          omega)
      rw [series_mul] at lower
      change Series f≤2*A at lower
      have bill : g*n≤(2*p+1)*n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        have pay' := Nat.mul_le_mul_left 2 pay.1
        omega
      exact (Nat.mul_le_mul_right_iff n0).mp bill
    · omega

theorem no_passive_iff (C : RawLedger F n spare T₀ T ε) (n0 : 0<n) :
    passive (totalEdges C.ordinary) n=0 ↔ C.ordinaryCount=0 := by
  constructor
  · intro hp
    have pay := (passive_bounds (totalEdges C.ordinary) n n0).1
    rw [hp,Nat.zero_mul] at pay
    apply Nat.eq_zero_of_not_pos
    intro h
    have pos : 0<C.ordinaryCount := by omega
    let i : Fin C.ordinaryCount := ⟨0,pos⟩
    have one := series_le (fun j => if i=j then (C.ordinary i).size else 0) (fun j =>
      (C.ordinary j).size) (by intro j; by_cases e : i=j <;> simp [e])
    rw [series_point] at one
    change (C.ordinary i).size≤totalEdges C.ordinary at one
    have p := C.ordinary_positive i
    omega
  · intro he
    have h := (C.ordinary_count n0).1
    omega

/-- Existing induced-matching theorem applies to the actual ordinary
guests when their reclassification threshold is the dispatch scale. -/
theorem induced_supply {I : Nat} (C : RawLedger F n spare (n/(2*I)) T ε)
    (ipos : 1≤I) (i : Fin C.ordinaryCount) :
    ∃ L : List (Edge (C.ordinary i).order), InducedSlots (C.ordinary i) (64*I) L ∧
      n < (10000*(I*I))*L.length := by
  apply ordinary_slot_supply _ n I ipos (C.ordinaryFit i)
  have pos : 0<2*I := by omega
  have h := C.ordinaryCore i
  have lower : ¬ ((C.ordinary i).coreExcess*(2*I)≤n) := by
    intro le
    exact (Nat.not_le_of_gt h) ((Nat.le_div_iff_mul_le pos).mpr le)
  have cc : (C.ordinary i).coreExcess≤(C.ordinary i).coreCount := Nat.sub_le _ _
  have mult := Nat.mul_le_mul (show 2*I≤4*I by omega) cc
  rw [Nat.mul_comm (2*I)] at mult
  omega

end RawLedger
end BHPT.SmallCore
