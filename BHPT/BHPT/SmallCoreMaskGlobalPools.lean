module
public import BHPT.SmallCoreMaskRequestUnion
public import BHPT.SmallCoreTinyTilt

@[expose] public section

/-! Full diffuse-block masks. A column test for the weight assigned
to pool j is allowed to mention ANY two distinct original host
labels, including a tip outside j. All cell restrictions are of one
global raw mask, so no copied independent per-cell model is used. -/
namespace BHPT.SmallCore.MaskCoins.GlobalPools
open SafePairs MaskGram Wide
variable {b q d k : Nat}

structure Pool (b : Nat) where
  size : Nat
  host : Fin size→Fin b
  injective : ∀ {x y},host x=host y→x=y
  fits : size≤b
  balanced : b≤22*size
  stock : WeightBook b

def Pool.localMask (P : Pool b) (mask : Fin b→Fin b→Bool) : Fin b→Fin P.size→Bool :=
  fun i x => mask i (P.host x)

theorem Pool.row_injective (P : Pool b) (i : Fin b) {x y : Fin P.size}
    (h : (i,P.host x)=(i,P.host y)) : x=y :=
  P.injective (congrArg Prod.snd h)

def Pool.row (P : Pool b) (i : Fin b) : Check b b :=
  linear (fun x => (i,P.host x)) (P.row_injective i)
    (fun _ => 1) (by intro; decide) (by intro; decide) (by have := P.fits; omega)

def Pool.rowPair (P : Pool b) (i j : Fin b) (ne : i≠j) : Check b b :=
  paired (fun x => (i,P.host x)) (fun x => (j,P.host x))
    (P.row_injective i) (P.row_injective j)
    (fun _ _ h => ne (congrArg Prod.fst h)) (fun _ => 1)
    (by intro; decide) (by intro; decide) (by have := P.fits; omega)

theorem Pool.row_value (P : Pool b) (i : Fin b) (ω : Addr b b→Bool) :
    (P.row i).observed false ω=rowCount (P.localMask (project ω)) i := by
  unfold Pool.row rowCount
  rw [linear_observed (inj:=P.row_injective i)]
  apply rowMass_congr
  intro x _
  rw [Rat.one_mul]
  rfl

theorem Pool.row_mean (P : Pool b) (i : Fin b) (σ : Rat) :
    Coins.expectation (fun _ => σ) (tape b b) ((P.row i).observed false)=σ*(P.size:Rat) := by
  unfold Pool.row
  rw [linear_expected (inj:=P.row_injective i),rowMass_const,List.length_finRange,Rat.one_mul]

theorem Pool.pair_value (P : Pool b) (i j : Fin b) (ne : i≠j) (ω : Addr b b→Bool) :
    (P.rowPair i j ne).observed false ω=overlapCount (P.localMask (project ω)) i j := by
  unfold Pool.rowPair overlapCount
  rw [paired_observed (fi:=P.row_injective i) (gi:=P.row_injective j)]
  apply rowMass_congr
  intro x _
  rw [Rat.one_mul]
  exact indicator_and (ω (i,P.host x)) (ω (j,P.host x))

theorem Pool.pair_mean (P : Pool b) (i j : Fin b) (ne : i≠j) (σ : Rat) :
    Coins.expectation (fun _ => σ) (tape b b) ((P.rowPair i j ne).observed false)=σ*σ*(P.size:Rat) := by
  unfold Pool.rowPair
  rw [paired_expected (fi:=P.row_injective i) (gi:=P.row_injective j),rowMass_const,List.length_finRange,Rat.one_mul]

def Pool.rowTests (P : Pool b) : List (Check b b × Bool) :=
  (List.finRange b).flatMap (fun i => [(P.row i,false),(P.row i,true)])

def Pool.pairTests (P : Pool b) : List (Check b b × Bool) :=
  (offDiag b).map (fun ij => (P.rowPair ij.val.1 ij.val.2 ij.property,false))

def Pool.tests (P : Pool b) : List (Check b b × Bool) :=
  P.rowTests ++ (P.pairTests ++
    (signedColumns P.stock (by omega : b≤22*b) ++ columnPairs P.stock (by omega : b≤22*b)))

theorem Pool.tests_length (P : Pool b) (b0 : 0<b) : P.tests.length≤20*b*b := by
  have row : P.rowTests.length=2*b := by
    simp only [Pool.rowTests,List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add,
      DegreeLedger.sum_map_const,List.length_finRange]
  have col : (signedColumns P.stock (by omega : b≤22*b)).length=4*(2*b) := by
    simp only [signedColumns,List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add,
      DegreeLedger.sum_map_const,List.length_finRange]
    exact Nat.mul_comm _ _
  have pair : P.pairTests.length≤b*b := by simpa [Pool.pairTests] using offDiag_length b
  have cp : (columnPairs P.stock (by omega : b≤22*b)).length=4*(offDiag b).length := by
    simp only [columnPairs,List.length_flatMap,List.length_map,DegreeLedger.sum_map_const,List.length_finRange]
    exact Nat.mul_comm _ _
  have extra := Nat.mul_le_mul_left 4 (offDiag_length b)
  have linear : b≤b*b := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (show 1≤b by omega)
  simp only [Pool.tests,List.length_append,row,col,cp]
  rw [show 20*b*b=20*(b*b) from Nat.mul_assoc _ _ _]
  omega

def tests (P : Fin 21→Pool b) : List (Check b b × Bool) :=
  (List.finRange 21).flatMap (fun j => (P j).tests)

theorem tests_length (P : Fin 21→Pool b) (b0 : 0<b) : (tests P).length≤10000*b*b := by
  unfold tests
  rw [List.length_flatMap]
  have h := DegreeLedger.sum_map_le (List.finRange 21) (fun j => (P j).tests.length) (fun _ => 20*b*b)
    (fun j _ => (P j).tests_length b0)
  rw [DegreeLedger.sum_map_const,List.length_finRange] at h
  exact Nat.le_trans h (by
    calc
      (20*b*b)*21=(21*20)*b*b := by ac_rfl
      _≤10000*b*b := Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (by decide : 21*20≤10000)))

structure Pool.Checked (P : Pool b) (σ e : Rat) (mask : Fin b→Fin b→Bool) : Prop where
  rows : ∀ i,σ*(P.size:Rat)-e≤rowCount (P.localMask mask) i ∧
    rowCount (P.localMask mask) i≤σ*(P.size:Rat)+e
  pairs : ∀ i j,i≠j→overlapCount (P.localMask mask) i j≤σ*σ*(P.size:Rat)+e
  reads : ∀ g x,σ*totalWeight P.stock g-e≤columnWeight P.stock mask g x ∧
    columnWeight P.stock mask g x≤σ*totalWeight P.stock g+e
  joint : ∀ g x y,x≠y→columnJoint P.stock mask g x y≤σ*σ*totalWeight P.stock g+e

theorem Pool.Checked.local_basic {P : Pool b} {σ e : Rat} {mask : Fin b→Fin b→Bool}
    (C : P.Checked σ e mask) : BasicMasks P.stock σ e (P.localMask mask) :=
  ⟨C.rows,C.pairs,fun g x => C.reads g (P.host x),
    fun g x y ne => C.joint g (P.host x) (P.host y) (fun eq => ne (P.injective eq))⟩

theorem Pool.checked_of_tests (P : Pool b) (σ e : Rat) (ω : Addr b b→Bool)
    (pass : ∀ t∈P.tests,t.1.observed t.2 ω-
      Coins.expectation (fun _ => σ) (tape b b) (t.1.observed t.2)<e) :
    P.Checked σ e (project ω) := by
  constructor
  · intro i
    have place (s : Bool) : (P.row i,s)∈P.tests :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by cases s <;> simp⟩)
    have lo := pass _ (place true)
    have hi := pass _ (place false)
    change (P.row i).observed true ω-Coins.expectation (fun _ => σ) (tape b b)
      ((P.row i).observed true)<e at lo
    change (P.row i).observed false ω-Coins.expectation (fun _ => σ) (tape b b)
      ((P.row i).observed false)<e at hi
    rw [negative_observed,negative_expected,P.row_value,P.row_mean] at lo
    rw [P.row_value,P.row_mean] at hi
    constructor <;> grind
  · intro i j ne
    let p : {p : Addr b b // p.1≠p.2} := ⟨(i,j),ne⟩
    have place : (P.rowPair i j ne,false)∈P.tests :=
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,offDiag_member p,rfl⟩))
    have hi := pass _ place
    change (P.rowPair i j ne).observed false ω-Coins.expectation (fun _ => σ) (tape b b)
      ((P.rowPair i j ne).observed false)<e at hi
    rw [P.pair_value,P.pair_mean] at hi
    grind
  · intro g x
    let small : b≤22*b := by omega
    let A := oneColumn P.stock small g x
    have place (s : Bool) : (A,s)∈P.tests :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨g,List.mem_finRange _,List.mem_flatMap.mpr
          ⟨x,List.mem_finRange _,by cases s <;> simp [A]⟩⟩)))
    have lo := pass _ (place true)
    have hi := pass _ (place false)
    change A.observed true ω-Coins.expectation (fun _ => σ) (tape b b) (A.observed true)<e at lo
    change A.observed false ω-Coins.expectation (fun _ => σ) (tape b b) (A.observed false)<e at hi
    rw [negative_observed,negative_expected] at lo
    dsimp [A] at lo hi
    rw [column_observed,column_mean] at lo hi
    constructor <;> grind
  · intro g x y ne
    let p : {p : Addr b b // p.1≠p.2} := ⟨(x,y),ne⟩
    let small : b≤22*b := by omega
    let A := twoColumns P.stock small g x y ne
    have place : (A,false)∈P.tests :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨g,List.mem_finRange _,List.mem_map.mpr ⟨p,offDiag_member p,rfl⟩⟩)))
    have hi := pass _ place
    change A.observed false ω-Coins.expectation (fun _ => σ) (tape b b) (A.observed false)<e at hi
    dsimp [A] at hi
    rw [columns_observed,columns_mean] at hi
    grind

theorem Pool.slack_down (P : Pool b) (d0 : 0<d) : slack b (22*d)≤slack P.size d := by
  unfold slack
  push_cast
  have dpos : 0<(d:Rat) := Rat.natCast_pos.mpr d0
  have e : (0:Rat)<22*(d:Rat) := Rat.mul_pos (by decide) dpos
  have size := Rat.natCast_le_natCast.mpr P.balanced
  push_cast at size
  apply Rat.le_of_mul_le_mul_right _ e
  rw [Rat.div_mul_cancel (Rat.ne_of_gt e)]
  have k : (P.size:Rat)/(d:Rat)*(d:Rat)=(P.size:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt dpos)
  grind

theorem Pool.Checked.le_slack {P : Pool b} {σ e E : Rat} {mask : Fin b→Fin b→Bool}
    (C : P.Checked σ e mask) (more : e≤E) : P.Checked σ E mask :=
  ⟨fun i => by have h := C.rows i; constructor <;> grind,
   fun i j neq => by have h := C.pairs i j neq; grind,
   fun g x => by have h := C.reads g x; constructor <;> grind,
   fun g x y neq => by have h := C.joint g x y neq; grind⟩

/-- The actual simultaneous mask also certifies full block
intersections, with one common set of original guest/host addresses. -/
theorem global_mask (P : Fin 21→Pool b) (d0 : 0<d)
    (wide : threshold (22*d) k≤b) :
    ∃ ω∈Coins.outcomes (tape b b),
      (∀ j,(P j).Checked sigma (slack (P j).size d) (project ω)) ∧
      ∀ I : List (Fin b),I.length=k→I.Nodup→commonCount I (project ω)≤2*(b:Rat)*sigma^k := by
  have b0 : 0<b := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) wide
  obtain ⟨ω,live,reads,inter⟩ := shared_mask_exists (tests P) (by omega) (tests_length P b0) wide (by omega)
  refine ⟨ω,live,?_,inter⟩
  intro j
  have pass : ∀ t∈(P j).tests,t.1.observed t.2 ω-
      Coins.expectation (fun _ => sigma) (tape b b) (t.1.observed t.2)<slack b (22*d) :=
    fun t h => reads t (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,h⟩)
  exact ((P j).checked_of_tests sigma _ ω pass).le_slack ((P j).slack_down d0)


/-- Existing original-order calibration, now with the fixed
cross-pool slack factor included in the denominator parameter. -/
theorem global_mask_growing (P : Fin 21→Pool b) (d Q n k : Nat)
    (d0 : 0<d) (Q0 : 0<Q) (order : originalGrowingOrder (22*d) Q≤n)
    (cells : 2*(n/(2*Q))≤22*b) (rank : k≤8*(n.log2.log2+2)) :
    ∃ ω∈Coins.outcomes (tape b b),
      (∀ j,(P j).Checked sigma (slack (P j).size d) (project ω)) ∧
      ∀ I : List (Fin b),I.length=k→I.Nodup→commonCount I (project ω)≤2*(b:Rat)*sigma^k := by
  have all : max (44*Q) (growingLocalCutoff (22*d))≤b :=
    one_pool_floor n Q b _ Q0 order cells
  have b1 := Nat.le_trans (Nat.le_max_left _ _) all
  have b0 : 0<b := by omega
  have lg := loglog_square b0 (original_order_le_square n Q b Q0 b1 cells)
  have kB : k≤8*(b.log2.log2+4) := by omega
  have b2 := Nat.le_trans (Nat.le_max_right _ _) all
  exact global_mask P d0 (threshold_of_growingOrder (22*d) b k b2 kB)

end BHPT.SmallCore.MaskCoins.GlobalPools
