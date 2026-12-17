module
public import BHPT.SmallCoreTinyPhysicalReads

@[expose] public section

/-! Tiny ordinary-type final placement. All selected normalized
host and cross-mask readouts belong to the same full original
parent-first trace, with exact old/new core-edge ownership. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide Coins Nibble
open Chronology (Ledger Task)
variable {F : Family b} {p r : Nat} {B : Rat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
  {kind : Task F p r→ChoiceKind} {weight : Fin b→Rat}
  {positive : ∀ x,0<weight x} {price : Ledger F r→Task F p r→Fin b→Rat}

def hostTests (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r) : List (Test F p r B) :=
  (List.finRange b).flatMap (fun x => [namedTest scale B B0 j x false,namedTest scale B B0 j x true])

def pairTests (P : SampleFactorial.PoolLayout b p) (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r) :
    List (Test F p r B) :=
  (offDiag b).map (fun xy => pairTest P scale B B0 j xy.val.1 xy.val.2)

def finalTests (P : SampleFactorial.PoolLayout b p) (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r) :
    List (Test F p r B) := hostTests scale B B0 j ++ pairTests P scale B B0 j

theorem final_test_bound (P : SampleFactorial.PoolLayout b p) (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r)
    (N : Nat) (N2 : 2≤N) (small : b≤N) :
    (4:Rat)*((b+(finalTests (F:=F) P scale B B0 j).length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N 4 := by
  have hostSize : (hostTests (F:=F) (p:=p) scale B B0 j).length=2*b := by
    simp only [hostTests,List.length_flatMap,List.length_cons,List.length_nil,Nat.zero_add,
      DegreeLedger.sum_map_const,List.length_finRange]
  have pairSize : (pairTests (F:=F) P scale B B0 j).length≤b*b := by
    simpa only [pairTests,List.length_map] using offDiag_length b
  let d := 2^(N.log2+1)
  have Nlt : N<d := Nat.lt_log2_self
  have d4 : 3≤d := by omega
  have Nsq : b*b≤d*d := Nat.mul_le_mul (by omega) (by omega)
  have d2 : d≤d*d := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right d (show 1≤d by omega)
  have sq : 1≤d*d := Nat.mul_pos (by omega) (by omega)
  have many : 4*(b+(finalTests (F:=F) P scale B B0 j).length)+1≤17*(d*d) := by
    simp only [finalTests,List.length_append,hostSize]
    omega
  have exp : 17*(d*d)≤d^7 := by
    have D5 : 17≤d^5 := Nat.le_trans (by decide : 17≤3^5) (Nat.pow_le_pow_left d4 _)
    have h := Nat.mul_le_mul_right (d*d) D5
    rw [←Nat.pow_two d,←Nat.pow_add] at h
    simpa only [Nat.pow_two] using h
  have fill : 4*(b+(finalTests (F:=F) P scale B B0 j).length)+1≤2^dyadicOrder N 4 := by
    have e := Nat.le_trans many exp
    unfold dyadicOrder
    change _≤2^(7*(N.log2+1))
    rw [Nat.mul_comm 7, Nat.pow_mul]
    exact e
  have ans := Rat.natCast_le_natCast.mpr fill
  push_cast at ans ⊢
  exact ans

variable {a : Fin b} {S : Ledger F r} {T : List (Task F p r)} {Q : Weighted.Run b T.length}

theorem actual_tiny_finish (scale : Nat) (scale0 : 0<scale) (j : Fin r)
    (D : Walk P mode a (capStop scale j) (choosePolicy P mode kind weight positive price) S T Q)
    (B0 : 0≤B) (N : Nat) (N2 : 2≤N) (small : b≤N) (z eps : Rat)
    (z0 : 0<z) (z1 : z≤1) (eps0 : 0≤eps) (eps1 : eps≤(1:Rat)/10^8)
    (large : tinyCutoff 4 z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (same : ∀ t∈T,t.read.weight=normalizedIncrement scale t j)
    (fit : ∀ t∈T,t.read.weight≤B)
    (ordinary : ∀ t∈T,kind t≠.proportional→t.read.weight=0)
    (start : ∀ x,S.usage j x=0) (reserved : S.block.Reserved) (distinct : S.block.DistinctOriginal)
    (flag : Fin p→Fin b→Bool) (w1 : ∀ x,weight x≤(102:Rat)/100)
    (stocks : ∀ x,Stock P (T.map Task.read) x flag eps)
    (rowBudgets : ∀ tr,Q.Reached tr→∀ x,RowBudgets D tr x flag eps)
    (missing : ∀ tr,Q.Reached tr→capStop scale j (D.realized tr)=false→∀ x,
      rowMass (D.entered tr) (make x x flag).missed≤eps) :
    ∃ tr,Q.Reached tr ∧ Chronology.Trace P mode S T tr (D.realized tr) ∧
      (D.realized tr).block.Reserved ∧ (D.realized tr).block.DistinctOriginal ∧
      (∀ x,weight x*meanOf P (T.map Task.read) x-(12500*eps+z)≤(D.realized tr).usage j x/(scale:Rat) ∧
        (D.realized tr).usage j x/(scale:Rat)≤weight x*meanOf P (T.map Task.read) x+(12500*eps+z)) ∧
      ∀ x y,x≠y→pairedWeight P x y T tr≤(3:Rat)/1000+z := by
  let H (x : Fin b) := fun (S : Ledger F r) (t : Task F p r) (y : Fin b) => physicalRead scale B j x S t y
  let Qp (x y : Fin b) := physicalPair (F:=F) P scale B j x y
  let L := finalTests (F:=F) P scale B B0 j
  have hFit (t : Task F p r) (yes : t∈T) : normalizedIncrement scale t j≤B := by
    rw [←same t yes]; exact fit t yes
  have hostBound (tr : List (Fin b)) (live : Q.Reached tr) (x : Fin b) :
      ((D.score B0 (H x) (physical_read_bounds scale B B0 j x)).observed tr).2≤
        weight x*meanOf P (T.map Task.read) x+12500*eps := by
    rw [read_matches D tr live B0 scale j x same fit]
    exact forecast_upper D tr live x flag eps eps0 eps1 (w1 x) (stocks x) (rowBudgets tr live x) ordinary
  have hostMeans (x : Fin b) (tr : List (Fin b)) (live : Q.Reached tr) :
      ((D.score B0 (H x) (physical_read_bounds scale B B0 j x)).observed tr).2≤2 := by
    refine Rat.le_trans (hostBound tr live x) ?_
    have e := Rat.mul_le_mul_of_nonneg_left (stocks x).scale (Rat.le_of_lt (positive x))
    have f := w1 x
    grind
  have pairMean (tr : List (Fin b)) (live : Q.Reached tr) (x y : Fin b) (ne : x≠y) :
      ((D.score B0 (Qp x y) (physical_pair_bounds scale B B0 j x y)).observed tr).2≤(3:Rat)/1000 := by
    rw [pair_matches D tr live B0 scale j x y same fit]
    exact forecast_pair D tr live x y (fun e => ne e.symm) flag eps eps1 (w1 x)
      (stocks x) (rowBudgets tr live x) ordinary
  have extraMeans : ∀ e∈L,∀ tr,Q.Reached tr→((D.score B0 e.read e.bounded).observed tr).2≤2 := by
    intro e he tr live
    rcases List.mem_append.mp he with hs | ps
    · obtain ⟨x,xm,on⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at on
      rcases on with e0 | e1
      · subst e; exact hostMeans x tr live
      · subst e; exact hostMeans x tr live
    · obtain ⟨xy,xym,ex⟩ := List.mem_map.mp ps
      subst e
      exact Rat.le_trans (pairMean tr live xy.val.1 xy.val.2 xy.property) (by decide +kernel)
  obtain ⟨tr,live,chain,loads,readouts⟩ := D.exact_no_stop scale scale0 j B0 L N 4 z z0 z1 large tiny hFit start
    hostMeans extraMeans (final_test_bound P scale B B0 j N N2 small)
  have safe := (capStop_iff scale j (D.realized tr)).mpr loads
  have paid := chain.paid_originals reserved distinct
  have scaleR : (0:Rat)<(scale:Rat) := Rat.natCast_pos.mpr scale0
  refine ⟨tr,live,chain,paid.1,paid.2,?_,?_⟩
  · intro x
    have inList (neg : Bool) : namedTest (F:=F) (p:=p) scale B B0 j x neg∈L :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,List.mem_finRange _,by cases neg <;> simp⟩)
    have lower := forecast_lower D tr live safe x flag eps eps0 eps1 (w1 x) (stocks x)
      (rowBudgets tr live x) ordinary (missing tr live safe x)
    have e : ((D.score B0 (H x) (physical_read_bounds scale B B0 j x)).observed tr).2=
        rowMass (D.entered tr) (fun V =>
          V.forecast (fun _ t y => if y=x then t.read.weight else 0)) :=
      read_matches D tr live B0 scale j x same fit
    constructor
    · obtain ⟨u,U,h⟩ := readouts _ (inList true)
      have value := U.materializes_load scale scale0 B j x hFit
      simp only [start x,Rat.natCast_ofNat,Rat.zero_add] at value
      have val : u=(D.realized tr).usage j x/(scale:Rat) := by
        rw [←value,Rat.mul_div_cancel (Rat.ne_of_gt scaleR)]
      change ((D.score B0 (H x) (physical_read_bounds scale B B0 j x)).observed tr).2-u<z at h
      rw [e,val] at h
      grind
    · obtain ⟨u,U,h⟩ := readouts _ (inList false)
      have value := U.materializes_load scale scale0 B j x hFit
      simp only [start x,Rat.natCast_ofNat,Rat.zero_add] at value
      have val : u=(D.realized tr).usage j x/(scale:Rat) := by
        rw [←value,Rat.mul_div_cancel (Rat.ne_of_gt scaleR)]
      change u-((D.score B0 (H x) (physical_read_bounds scale B B0 j x)).observed tr).2<z at h
      have cap := hostBound tr live x
      rw [val] at h
      grind
  · intro x y ne
    let xy : {v : Addr b b // v.1≠v.2} := ⟨(x,y),ne⟩
    have hmem : pairTest (F:=F) P scale B B0 j x y∈L :=
      List.mem_append_right _ (List.mem_map.mpr ⟨xy,offDiag_member xy,rfl⟩)
    obtain ⟨u,U,h⟩ := readouts _ hmem
    change u-((D.score B0 (Qp x y) (physical_pair_bounds scale B B0 j x y)).observed tr).2<z at h
    have val := actual_pair scale j x y U safe same fit
    have limit := pairMean tr live x y ne
    rw [val] at h
    grind

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
