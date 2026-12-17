module
public import BHPT.SmallCoreMaskCoinStats

@[expose] public section

/-! Native row, row-overlap, weighted-column, and weighted-column
overlap tests, all taken on one common typed mask tape. -/
namespace BHPT.SmallCore.MaskCoins
open SafePairs MaskGram
variable {b q : Nat}

def project (ω : Addr b q→Bool) : Fin b→Fin q→Bool := fun i x => ω (i,x)

theorem rowInjective (i : Fin b) {x y : Fin q} (h : (i,x)=(i,y)) : x=y :=
  congrArg Prod.snd h

theorem columnInjective (x : Fin q) {i j : Fin b} (h : (i,x)=(j,x)) : i=j :=
  congrArg Prod.fst h

theorem indicator_and (u v : Bool) : Coins.indicator (u && v)=Coins.indicator u*Coins.indicator v := by
  cases u <;> cases v <;> simp [Coins.indicator,Rat.mul_zero]

def oneRow (i : Fin b) : Check b q :=
  linear (fun x => (i,x)) (rowInjective i) (fun _ => 1)
    (by intro x; decide) (by intro x; decide) (by omega)

def twoRows (i j : Fin b) (ne : i≠j) : Check b q :=
  paired (fun x => (i,x)) (fun x => (j,x)) (rowInjective i)
    (rowInjective j) (fun _ _ h => ne (congrArg Prod.fst h))
    (fun _ => 1) (by intro x; decide) (by intro x; decide) (by omega)

structure WeightBook (b : Nat) where
  weight : Fin 4→Fin b→Rat
  nonneg : ∀ g i,0≤weight g i
  cap : ∀ g i,weight g i≤2

def oneColumn (book : WeightBook b) (small : b≤22*q) (g : Fin 4) (x : Fin q) : Check b q :=
  linear (fun i => (i,x)) (columnInjective x) (book.weight g)
    (book.nonneg g) (book.cap g) (by omega)

def twoColumns (book : WeightBook b) (small : b≤22*q) (g : Fin 4) (x y : Fin q) (ne : x≠y) :
    Check b q :=
  paired (fun i => (i,x)) (fun i => (i,y)) (columnInjective x)
    (columnInjective y) (fun _ _ h => ne (congrArg Prod.snd h))
    (book.weight g) (book.nonneg g) (book.cap g) (by omega)

def columnWeight (book : WeightBook b) (mask : Fin b→Fin q→Bool) (g : Fin 4) (x : Fin q) : Rat :=
  rowMass (List.finRange b) (fun i => book.weight g i * bit mask i x)

def columnJoint (book : WeightBook b) (mask : Fin b→Fin q→Bool) (g : Fin 4) (x y : Fin q) : Rat :=
  rowMass (List.finRange b) (fun i => book.weight g i * (bit mask i x*bit mask i y))

def totalWeight (book : WeightBook b) (g : Fin 4) : Rat := rowMass (List.finRange b) (book.weight g)

theorem row_observed (i : Fin b) (ω : Addr b q→Bool) :
    (oneRow (q:=q) i).observed false ω=rowCount (project ω) i := by
  unfold oneRow rowCount
  rw [linear_observed (inj:=rowInjective i)]
  apply rowMass_congr
  intro x _
  simp only [Rat.one_mul,Coins.indicator,bit,project]
  rfl

theorem row_mean (σ : Rat) (i : Fin b) :
    Coins.expectation (fun _ => σ) (tape b q) ((oneRow i).observed false)=σ*(q:Rat) := by
  unfold oneRow
  rw [linear_expected (inj:=rowInjective i),rowMass_const,List.length_finRange,Rat.one_mul]

theorem rows_observed (i j : Fin b) (ne : i≠j) (ω : Addr b q→Bool) :
    (twoRows (q:=q) i j ne).observed false ω=overlapCount (project ω) i j := by
  unfold twoRows overlapCount
  rw [paired_observed (fi:=rowInjective i) (gi:=rowInjective j)]
  apply rowMass_congr
  intro x _
  change (1:Rat)*Coins.indicator (ω (i,x) && ω (j,x))=
    Coins.indicator (ω (i,x))*Coins.indicator (ω (j,x))
  rw [Rat.one_mul]
  exact indicator_and (ω (i,x)) (ω (j,x))

theorem rows_mean (σ : Rat) (i j : Fin b) (ne : i≠j) :
    Coins.expectation (fun _ => σ) (tape b q) ((twoRows i j ne).observed false)=σ*σ*(q:Rat) := by
  unfold twoRows
  rw [paired_expected (fi:=rowInjective i) (gi:=rowInjective j),rowMass_const,List.length_finRange,Rat.one_mul]

theorem column_observed (W : WeightBook b) (small : b≤22*q) (g : Fin 4) (x : Fin q) (ω : Addr b q→Bool) :
    (oneColumn W small g x).observed false ω=columnWeight W (project ω) g x := by
  unfold oneColumn columnWeight
  rw [linear_observed (inj:=columnInjective x)]
  rfl

theorem column_mean (W : WeightBook b) (small : b≤22*q) (σ : Rat) (g : Fin 4) (x : Fin q) :
    Coins.expectation (fun _ => σ) (tape b q) ((oneColumn W small g x).observed false)=σ*totalWeight W g :=
  linear_expected (inj:=columnInjective x) σ

theorem columns_observed (W : WeightBook b) (small : b≤22*q) (g : Fin 4) (x y : Fin q)
    (ne : x≠y) (ω : Addr b q→Bool) :
    (twoColumns W small g x y ne).observed false ω=columnJoint W (project ω) g x y := by
  unfold twoColumns columnJoint
  rw [paired_observed (fi:=columnInjective x) (gi:=columnInjective y)]
  apply rowMass_congr
  intro i _
  have a : Coins.indicator (ω (i,x) && ω (i,y))=
      bit (project ω) i x*bit (project ω) i y :=
    indicator_and (ω (i,x)) (ω (i,y))
  rw [a]

theorem columns_mean (W : WeightBook b) (small : b≤22*q) (σ : Rat) (g : Fin 4) (x y : Fin q)
    (ne : x≠y) :
    Coins.expectation (fun _ => σ) (tape b q) ((twoColumns W small g x y ne).observed false)=
      σ*σ*totalWeight W g :=
  paired_expected (fi:=columnInjective x) (gi:=columnInjective y) σ

end BHPT.SmallCore.MaskCoins
