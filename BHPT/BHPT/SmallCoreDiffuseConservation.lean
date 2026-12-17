module
public import BHPT.SmallCoreDiffuseCellBills

@[expose] public section

/-! Conservation bypass for the combined cell means.
Only *upper* pool allocations and the spread within each cell are
needed. Global conservation forces the lower bound because any
underweight cell would affect at least b/22 hosts. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory
open Weighted.Hybrid.TinyTape MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b}
  {X E : Ledger F 3} {st pt : List (Fin b)}

private theorem equal_sides (G : BipartiteCopies b b p) :
    rowMass (List.finRange b) (fun i => (G.leftDegree i:Rat))=
    rowMass (List.finRange b) (fun x => (G.rightDegree x:Rat)) := by
  rw [rowMass_nat,rowMass_nat]
  unfold BipartiteCopies.leftDegree BipartiteCopies.rightDegree
  rw [mass_bucket _ (List.nodup_finRange _),mass_bucket _ (List.nodup_finRange _)]
  simp [List.mem_finRange]

theorem physical_total_lower (h : FullCore E.block)
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (b0 : 0<b) (t0 : 0≤exactMean F) (ρ0 : 0≤ρ)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage) :
    (b:Rat)*exactMean F≤rowMass (List.finRange b) (A.largeBills ip X E)+
      (adverse ρ (exactMean F) R+(T:Rat))*(b:Rat) := by
  let G := MultiLeaf.copies h.frames
  let a := adverse ρ (exactMean F) R
  have guest (i : Fin b) : ((F i).size:Rat)≤(G.leftDegree i:Rat)+(T:Rat) := by
    have eq := (F i).core_edge_count ((h.live i).mem_iff.mp (h.anchor i))
    have c := core i
    have bill := h.guest_stock i
    change (G.leftDegree i)+_=_ at bill
    rw [←Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr (by omega)
  have left := rowMass_le (List.finRange b) _ _ (fun i _ => guest i)
  rw [exact_mean_weights,←exact_mean_total F b0,rowMass_add,rowMass_const,
    List.length_finRange,equal_sides] at left
  have host (x : Fin b) : (G.rightDegree x:Rat)≤A.largeBills ip X E x+a := by
    rw [A.host_degree_bill ip h sample post x,Rat.add_assoc]
    exact Rat.add_le_add_left.mpr (A.owner_bad_charge ip h post t0 ρ0 upper core tip initialBad x)
  have right := rowMass_le (List.finRange b) _ _ (fun x _ => host x)
  rw [rowMass_add,rowMass_const,List.length_finRange] at right
  rw [Rat.add_mul,←Rat.add_assoc]
  exact Rat.le_trans left (Rat.add_le_add_right.mpr right)

private theorem cell_indicator (b : Nat) (j : Fin 21) (v : Rat) :
    rowMass (List.finRange b) (fun y => if label y=j then v else 0)=v*(cellSize b j:Rat) := by
  let L := (List.finRange b).filter (fun y => decide (label y=j))
  let R := (List.finRange (cellSize b j)).map (location b j)
  have p : L.Perm R := by
    have nd : R.Nodup := List.Pairwise.map _ (fun _ _ ne eq =>
      ne (location_injective b j eq)) (List.nodup_finRange _)
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr
    intro y
    constructor
    · intro m
      obtain ⟨u,e⟩ := label_location b j y (of_decide_eq_true (List.mem_filter.mp m).2)
      exact List.mem_map.mpr ⟨u,List.mem_finRange _,e⟩
    · intro m
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (location_label _ _ _)⟩
  have eq : rowMass L (fun _ => v)=v*(cellSize b j:Rat) := by
    rw [rowMass_const,p.length_eq]
    simp only [R,List.length_map,List.length_finRange]
  simpa only [L,rowMass_filter,decide_eq_true_eq] using eq

/-- Physical within-cell oscillation; unlike a bound around a specified
center, this has no compatibility hypothesis across different cells. -/
def CellSpread (L : Fin b→Rat) (u : Rat) : Prop :=
  ∀ x y,label x=label y→L x≤L y+u

private theorem cell_arithmetic {t ρ b q V W u : Rat}
    (q0 : 0<q) (t0 : 0≤t) (ρ0 : 0≤ρ)
    (cut : b≤21*q+20) (size : b≤22*q) (many : 1≤b*ρ)
    (sum : 21*W≤b*t+126*ρ*t*b) (low : (V-u)*q≤W) :
    V≤t+154*ρ*t+u := by
  have n := Rat.mul_le_mul_of_nonneg_right cut t0
  have bound := Rat.mul_le_mul_of_nonneg_right many t0
  have cap := Rat.mul_le_mul_of_nonneg_left size (Rat.mul_nonneg ρ0 t0)
  apply Rat.le_of_mul_le_mul_right _ q0
  grind

theorem within_cell_upper (L : Fin b→Rat) (large : 462≤b) (u t ρ : Rat)
    (t0 : 0≤t) (ρ0 : 0≤ρ) (many : 1≤(b:Rat)*ρ)
    (sum : ∀ j,21*rowMass (List.finRange (cellSize b j)) (fun y => L (location b j y))≤
      (b:Rat)*t+126*ρ*t*(b:Rat)) (spread : CellSpread L u) (x : Fin b) :
    L x≤t+154*ρ*t+u := by
  let j := label x
  have cut : b≤21*cellSize b j+20 := by
    have jhi := j.isLt
    unfold cellSize
    omega
  have cut' := Rat.natCast_le_natCast.mpr cut
  have size := Rat.natCast_le_natCast.mpr (cell_balanced b large j)
  push_cast at cut' size
  have per (y : Fin (cellSize b j)) : L x-u≤L (location b j y) := by
    have a := spread x _ (location_label b j y).symm
    grind
  have lower := rowMass_le (List.finRange (cellSize b j)) _ _ (fun y _ => per y)
  rw [rowMass_const,List.length_finRange] at lower
  exact cell_arithmetic (Rat.natCast_pos.mpr (cell_pos b large j)) t0 ρ0 cut' size many (sum j) lower

/-- If one physical host were appreciably underweight, its whole
cell would lose more than all remaining sites can restore. -/
theorem conserved_cell_band (L : Fin b→Rat) (large : 462≤b) (u t c a : Rat)
    (u0 : 0≤u) (c0 : 0≤c) (a0 : 0≤a)
    (sum : (b:Rat)*t≤rowMass (List.finRange b) L+a*(b:Rat))
    (high : ∀ x,L x≤t+c+u) (spread : CellSpread L u) (x : Fin b) :
    t-22*(a+c+u)≤L x ∧ L x≤t+22*(a+c+u) := by
  let j := label x
  have per (y : Fin b) : L y+(if label y=j then t+c-L x else 0)≤t+c+u := by
    by_cases eq : label y=j
    · rw [ite_eq_left eq]
      have k := spread y x eq
      grind
    · rw [ite_eq_right eq,Rat.add_zero]
      exact high y
  have total := rowMass_le (List.finRange b) _ _ (fun y _ => per y)
  rw [rowMass_add,cell_indicator,rowMass_const,List.length_finRange] at total
  have size := Rat.natCast_le_natCast.mpr (cell_balanced b large j)
  push_cast at size
  have p := Rat.mul_le_mul_of_nonneg_left size
    (Rat.add_nonneg (Rat.add_nonneg a0 c0) u0)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (cell_pos b large j))
    have r := Rat.mul_nonneg c0 (Rat.natCast_nonneg (a:=cellSize b j))
    grind
  · have k := high x
    grind

/-- The exact allowance for translating intrapool oscillation to one
global discrepancy, including the 21-cell rounding and the minimum
cell size. -/
def totalError (T R : Nat) (ρ t u : Rat) : Rat :=
  22*(adverse ρ t R+(T:Rat)+154*ρ*t+u)

theorem reserve_of_cell_spread {h : FullCore E.block} {paid : List (SampleFactorial.Tickets.Copy h.frames × Fin b)}
    (pay : A.InternalPaid h paid)
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (shape : Qs.poolOf=label) (shape' : Qp.poolOf=label)
    (joint : A.JointPools ip) (balanced : ∀ i j,PoolBound (ρ:=ρ) A.pool i j (A.goodList i))
    (large : 462≤b) (t0 : 0≤exactMean F) (ρ0 : 0≤ρ) (many : 1≤(b:Rat)*ρ)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (n : Nat) (w0 : 0<ρ*(n:Rat)) (k : Int) (classify : ∀ i,sizeClass F ρ n i=k)
    (δ u : Rat) (δ0 : 0≤δ) (u0 : 0≤u) (slack : 125*δ≤sampleAlpha)
    (width : ρ*(n:Rat)+(T:Rat)+(b:Rat)≤δ*exactMean F)
    (capacity : totalError T R ρ (exactMean F) u+adverse ρ (exactMean F) R+(b:Rat)≤δ*exactMean F)
    (spread : CellSpread (A.largeBills ip X E) u) :
    (SampleFactorial.Tickets.residualGraph h.frames (paid.map Prod.fst)).DegreeBand
      (exactMean F) (δ*exactMean F) ∧
    Nonempty ((SampleFactorial.Tickets.residualGraph h.frames (paid.map Prod.fst)).Reserve
      (reserveSize (exactMean F))) := by
  have b0 : 0<b := by omega
  have cap := A.physical_cell_cap ip sample post shape shape' joint balanced h.size b0
  have high := within_cell_upper _ large u (exactMean F) ρ t0 ρ0 many cap spread
  have all := A.physical_total_lower ip h sample post b0 t0 ρ0 upper core tip initialBad
  have adv := A.owner_bad_charge ip h post t0 ρ0 upper core tip initialBad ⟨0,b0⟩
  have a0 := Rat.le_trans (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) adv
  have c0 := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤154) ρ0) t0
  have near := conserved_cell_band _ large _ _ _ _ u0 c0 (Rat.add_nonneg a0 Rat.natCast_nonneg)
    all high spread
  have band := A.initial_band ip h sample post t0 ρ0 upper core tip initialBad
    (by omega) n w0 k classify δ _ width capacity near
  exact InternalPaid.factor A pay (by omega) δ t0 δ0 slack band

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
