module
public import BHPT.SmallCoreMaskBasicTests

@[expose] public section

/-! Produce one actual mask for the complete native family of basic
tests. This closes the linear, pair, and rectangle mask constraints
without independently assuming any rectangle to be quasirandom. -/
namespace BHPT.SmallCore.MaskCoins
open SafePairs MaskGram
variable {b q d : Nat}

/-- Ordered distinct pairs, without evaluating any diagonal overlap test. -/
def offDiag (r : Nat) : List {p : Addr r r // p.1≠p.2} :=
  ((tape r r).filter fun p => decide (p.1≠p.2)).attachWith _ (fun p h => by
    simp only [List.mem_filter,decide_eq_true_eq] at h
    exact h.2)

theorem offDiag_member {r : Nat} (p : {p : Addr r r // p.1≠p.2}) : p∈offDiag r := by
  rw [offDiag,List.mem_attachWith]
  exact List.mem_filter.mpr ⟨tape_mem p.val,decide_eq_true p.property⟩

theorem offDiag_length (r : Nat) : (offDiag r).length≤r*r := by
  simp only [offDiag,List.length_attachWith]
  have a := List.length_filter_le (fun (p : Addr r r) => decide (p.1≠p.2)) (tape r r)
  simpa only [tape,Native.wholeSlots_length,List.length_finRange] using a

def signedRows (b q : Nat) : List (Check b q × Bool) :=
  (List.finRange b).flatMap fun i => [(oneRow i,false),(oneRow i,true)]

def rowPairs (b q : Nat) : List (Check b q × Bool) :=
  (offDiag b).map fun p => (twoRows p.val.1 p.val.2 p.property,false)

def signedColumns (W : WeightBook b) (small : b≤22*q) : List (Check b q × Bool) :=
  (List.finRange 4).flatMap fun g => (List.finRange q).flatMap fun x =>
    [(oneColumn W small g x,false),(oneColumn W small g x,true)]

def columnPairs (W : WeightBook b) (small : b≤22*q) : List (Check b q × Bool) :=
  (List.finRange 4).flatMap fun g => (offDiag q).map fun p =>
    (twoColumns W small g p.val.1 p.val.2 p.property,false)

def allTests (W : WeightBook b) (small : b≤22*q) : List (Check b q × Bool) :=
  signedRows b q ++ (rowPairs b q ++ (signedColumns W small ++ columnPairs W small))

theorem allTests_bound (W : WeightBook b) (small : b≤22*q) (q0 : 0<q) :
    (allTests W small).length≤1000*q*q := by
  have rows : (signedRows b q).length=2*b := by
    simp only [signedRows,List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add,
      DegreeLedger.sum_map_const,List.length_finRange]
  have cols : (signedColumns W small).length=4*(2*q) := by
    simp only [signedColumns,List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add,
      DegreeLedger.sum_map_const,List.length_finRange]
    exact Nat.mul_comm _ _
  have colp : (columnPairs W small).length=4*(offDiag q).length := by
    simp only [columnPairs,List.length_flatMap,List.length_map,DegreeLedger.sum_map_const,List.length_finRange]
    exact Nat.mul_comm _ _
  have rp : (rowPairs b q).length≤b*b := by simpa [rowPairs] using offDiag_length b
  have qp := Nat.mul_le_mul_left 4 (offDiag_length q)
  have square := Nat.mul_le_mul small small
  have rearr : (22*q)*(22*q)=484*(q*q) := by
    calc
      _=(22*22)*(q*q) := by ac_rfl
      _=_ := rfl
  rw [rearr] at square
  have linear : q≤q*q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right q (show 1≤q by omega)
  have big : 1000*q*q=1000*(q*q) := Nat.mul_assoc _ _ _
  simp only [allTests,List.length_append,rows,cols,colp]
  rw [big]
  omega

structure BasicMasks (W : WeightBook b) (σ e : Rat) (mask : Fin b→Fin q→Bool) : Prop where
  rows : ∀ i,σ*(q:Rat)-e≤rowCount mask i ∧ rowCount mask i≤σ*(q:Rat)+e
  rowOverlap : ∀ i j,i≠j→overlapCount mask i j≤σ*σ*(q:Rat)+e
  columns : ∀ g x,σ*totalWeight W g-e≤columnWeight W mask g x ∧
    columnWeight W mask g x≤σ*totalWeight W g+e
  columnOverlap : ∀ g x y,x≠y→columnJoint W mask g x y≤σ*σ*totalWeight W g+e

private theorem signed_bounds (C : Check b q) (ω : Addr b q→Bool) (σ e : Rat)
    (pos : C.observed false ω-Coins.expectation (fun _ => σ) (tape b q) (C.observed false)<e)
    (neg : C.observed true ω-Coins.expectation (fun _ => σ) (tape b q) (C.observed true)<e) :
    Coins.expectation (fun _ => σ) (tape b q) (C.observed false)-e≤C.observed false ω ∧
      C.observed false ω≤Coins.expectation (fun _ => σ) (tape b q) (C.observed false)+e := by
  rw [negative_observed,negative_expected] at neg
  grind

set_option maxHeartbeats 1000000 in
theorem basic_of_pass (W : WeightBook b) (small : b≤22*q) (σ e : Rat) (ω : Addr b q→Bool)
    (H : ∀ t∈allTests W small,
      t.1.observed t.2 ω-Coins.expectation (fun _ => σ) (tape b q) (t.1.observed t.2)<e) :
    BasicMasks W σ e (project ω) := by
  constructor
  · intro i
    have mem (a : Bool) : (oneRow i,a)∈allTests W small :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by cases a <;> simp⟩)
    have h := signed_bounds (oneRow i) ω σ _ (H (oneRow i,false) (mem false)) (H (oneRow i,true) (mem true))
    rw [row_mean,row_observed] at h
    exact h
  · intro i j ne
    let p : {p : Addr b b // p.1≠p.2} := ⟨(i,j),ne⟩
    have mem : (twoRows i j ne,false)∈allTests W small :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,offDiag_member p,by dsimp [p]⟩))
    have h := H _ mem
    change (twoRows i j ne).observed false ω-
      Coins.expectation (fun _ => σ) (tape b q) ((twoRows i j ne).observed false)<e at h
    rw [rows_mean,rows_observed] at h
    grind
  · intro g x
    have mem (a : Bool) : (oneColumn W small g x,a)∈allTests W small :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨g,List.mem_finRange _,List.mem_flatMap.mpr
          ⟨x,List.mem_finRange _,by cases a <;> simp⟩⟩)))
    have h := signed_bounds (oneColumn W small g x) ω σ _ (H (oneColumn W small g x,false) (mem false)) (H (oneColumn W small g x,true) (mem true))
    rw [column_mean,column_observed] at h
    exact h
  · intro g x y ne
    let p : {p : Addr q q // p.1≠p.2} := ⟨(x,y),ne⟩
    have mem : (twoColumns W small g x y ne,false)∈allTests W small :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨g,List.mem_finRange _,List.mem_map.mpr ⟨p,offDiag_member p,by dsimp [p]⟩⟩)))
    have h := H _ mem
    change (twoColumns W small g x y ne).observed false ω-
      Coins.expectation (fun _ => σ) (tape b q) ((twoColumns W small g x y ne).observed false)<e at h
    rw [columns_mean,columns_observed] at h
    grind

theorem actual_basic_mask (W : WeightBook b) (small : b≤22*q) (σ : Rat) (σRange : 0≤σ ∧ σ≤1)
    (large : maskCutoff d≤q) (pos : 0<d) :
    ∃ ω∈Coins.outcomes (tape b q),BasicMasks W σ (slack q d) (project ω) := by
  have base : 100≤maskCutoff d := Nat.pow_le_pow_left (Nat.le_max_left 10 _) 2
  have q0 : 0<q := Nat.lt_of_lt_of_le (by decide : 0<100) (Nat.le_trans base large)
  obtain ⟨ω,live,H⟩ := jointly_checked b q d σ σRange large pos (allTests W small) (allTests_bound W small q0)
  exact ⟨ω,live,basic_of_pass W small σ _ ω H⟩

theorem BasicMasks.rectangle {W : WeightBook b} {mask : Fin b→Fin q→Bool} {σ ζ : Rat}
    (B : BasicMasks W σ (slack q d) mask) (unit : 0≤σ ∧ σ≤1) (ζ0 : 0≤ζ) (d0 : 0<d)
    (pool : b≤22*q) (large : (44:Rat)≤ζ*ζ*(q:Rat))
    (accurate : 2904*((d:Rat)⁻¹)≤ζ*ζ)
    (I : List (Fin b)) (id : I.Nodup) (w : Fin q→Rat) (cap : Rat)
    (bounds : ∀ x,0≤w x ∧ w x≤cap) (cap0 : 0≤cap) :
    -(cap*ζ*(q:Rat)*(q:Rat))≤weightedRectangle σ mask I w ∧
      weightedRectangle σ mask I w≤cap*ζ*(q:Rat)*(q:Rat) := by
  have factor : slack q d=(d:Rat)⁻¹*(q:Rat) := by
    rw [slack,Rat.div_def,Rat.mul_comm]
  exact from_pair_counts σ ((d:Rat)⁻¹) ζ cap mask I id w bounds cap0 unit
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr d0))) ζ0 pool large accurate
    (fun i => factor ▸ (B.rows i).1)
    (fun i j ne => factor ▸ B.rowOverlap i j ne)

end BHPT.SmallCore.MaskCoins
