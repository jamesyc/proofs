module
public import BHPT.SmallCoreTinyCompletion

@[expose] public section

/-! The single global tilt belongs to the same physical cells as
the tested mask and paid sample. Marking one's own row exceptional
after the sample does not change the jointly checked raw mask. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide MaskCoins.GlobalPools
open MaskCoins.GlobalPools.CyclicCells
variable {b d : Nat}

def localIndex (x : Fin b) : Fin (cellSize b (label x)) :=
  ⟨x.val/21,by
    have xb := x.isLt
    unfold cellSize label
    dsimp only []
    omega⟩

theorem localIndex_location (j : Fin 21) (u : Fin (cellSize b j))
    (e : label (location b j u)=j) :
    Fin.cast (congrArg (cellSize b) e) (localIndex (location b j u))=u := by
  apply Fin.ext
  change (21*u.val+j.val)/21=u.val
  have hi := j.isLt
  omega

abbrev TiltFamily (b : Nat) := (j : Fin 21)→Tilt (cellSize b j)

namespace TiltFamily
variable (A : TiltFamily b)

def atCell (x : Fin b) (j : Fin 21) : Rat :=
  if e : label x=j then (A j).weight (Fin.cast (congrArg (cellSize b) e) (localIndex x)) else 0

def weight (x : Fin b) : Rat := rowMass (List.finRange 21) (A.atCell x)

theorem weight_exact (x : Fin b) (j : Fin 21) (h : label x=j) :
    A.weight x=(A j).weight (Fin.cast (congrArg (cellSize b) h) (localIndex x)) := by
  let t := (A j).weight (Fin.cast (congrArg (cellSize b) h) (localIndex x))
  have e (k : Fin 21) : A.atCell x k=if j=k then t else 0 := by
    by_cases q : j=k
    · subst k
      simp [atCell,h,t]
    · have n : label x≠k := fun e => q (h.symm.trans e)
      simp only [atCell,dite_eq_right n,ite_eq_right q]
  unfold weight
  rw [rowMass_congr _ _ _ (fun k _ => e k),rowMass_point _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange _)]

theorem weight_local (j : Fin 21) (u : Fin (cellSize b j)) :
    A.weight (location b j u)=(A j).weight u := by
  have h := location_label b j u
  rw [A.weight_exact _ j h,localIndex_location j u h]

theorem weight_band (x : Fin b) : (98:Rat)/100≤A.weight x ∧ A.weight x≤(102:Rat)/100 := by
  rw [A.weight_exact x (label x) rfl]
  exact (A (label x)).band _

theorem positive (x : Fin b) : 0<A.weight x := by
  rw [A.weight_exact x (label x) rfl]
  exact (A (label x)).positive _

def goodFlag (A : TiltFamily b) (large : 462≤b) (W : Fin 21→WeightBook b)
    (mask : Fin b→Fin b→Bool) (α : Rat) (j : Fin 21) (i : Fin b) : Bool :=
  let F := (pool b large W j).localMask mask
  decide (i∉(A j).outliers sigma α F false ∧ i∉(A j).outliers sigma α F true)

theorem good_flag (large : 462≤b) (W : Fin 21→WeightBook b)
    (mask : Fin b→Fin b→Bool) (α : Rat) (j : Fin 21) (i : Fin b)
    (h : A.goodFlag large W mask α j i=true) :
    i∉(A j).outliers sigma α ((pool b large W j).localMask mask) false ∧
      i∉(A j).outliers sigma α ((pool b large W j).localMask mask) true :=
  of_decide_eq_true h

theorem badFlag_count (large : 462≤b) (W : Fin 21→WeightBook b)
    (mask : Fin b→Fin b→Bool) (α : Rat) (α0 : 0<α) (j : Fin 21) (d0 : 0<d)
    (checked : (pool b large W j).Checked sigma (slack (cellSize b j) d) mask)
    (big : (44:Rat)≤(α*α)*(α*α)*(cellSize b j:Rat))
    (room : 2904*((d:Rat)⁻¹)≤(α*α)*(α*α)) :
    (((List.finRange b).filter (fun i => !A.goodFlag large W mask α j i)).length:Rat)≤
      4*α*(cellSize b j:Rat) := by
  classical
  let P := pool b large W j
  let F := P.localMask mask
  let bad := (List.finRange b).filter (fun i => !A.goodFlag large W mask α j i)
  let l := (A j).outliers sigma α F false
  let u := (A j).outliers sigma α F true
  have sub : ∀ x∈bad,x∈l++u := by
    intro x yes
    have b := (List.mem_filter.mp yes).2
    have no : ¬(x∉l ∧ x∉u) := by
      intro both
      have t : A.goodFlag large W mask α j x=true := decide_eq_true both
      rw [t] at b
      contradiction
    by_cases c : x∈l
    · exact List.mem_append_left _ c
    · have d : x∈u := Classical.byContradiction (fun e => no ⟨c,e⟩)
      exact List.mem_append_right _ d
  have nd : bad.Nodup := (List.nodup_finRange b).filter _
  have Len := nd.length_le_of_subset sub
  rw [List.length_append] at Len
  have Cast := Rat.natCast_le_natCast.mpr Len
  rw [Rat.natCast_add] at Cast
  have h (s : Bool) := (A j).actual_outlier_count F checked.local_basic sigma_unit α0 (cell_pos b large j)
    d0 P.balanced big room s
  change (bad.length:Rat)≤4*α*(cellSize b j:Rat)
  have b1 : (l.length:Rat)≤2*α*(cellSize b j:Rat) := h false
  have b2 : (u.length:Rat)≤2*α*(cellSize b j:Rat) := h true
  grind

end TiltFamily
end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
