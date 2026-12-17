module
public import BHPT.SmallCoreWeightedEntered

@[expose] public section

/-! The selected tiny-mode trace cannot cross the actual ordinary
load cap. The checked normalized moment read is the change of the
physical load counter, not a parallel quantity. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted
open SafePairs Coins Nibble LoadCaps
open Chronology (Ledger Task ready options next)
variable {F : Family b} {r p : Nat}

def capStop (scale : Nat) (j : Fin r) (S : Ledger F r) : Bool :=
  (List.finRange b).any (fun x => decide (4*scale<S.usage j x))

theorem capStop_iff (scale : Nat) (j : Fin r) (S : Ledger F r) :
    capStop scale j S=false↔∀ x,S.usage j x≤4*scale := by
  unfold capStop
  rw [List.any_eq_false]
  constructor
  · intro h x
    have e := h x (List.mem_finRange _)
    have n : ¬4*scale<S.usage j x := by simpa only [decide_eq_true_eq] using e
    omega
  · intro h x _
    simp only [decide_eq_true_eq]
    have := h x
    omega

def normalizedIncrement (scale : Nat) (t : Task F p r) (j : Fin r) : Rat :=
  (t.increment j:Rat)/(scale:Rat)

theorem normalized_increment0 (scale : Nat) (t : Task F p r) (j : Fin r) :
    0≤normalizedIncrement scale t j := by
  by_cases e : scale=0
  · subst scale; simp [normalizedIncrement,Rat.div_def,Rat.mul_zero]
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))))

def physicalRead (scale : Nat) (B : Rat) (j : Fin r) (x : Fin b)
    (_ : Ledger F r) (t : Task F p r) (y : Fin b) : Rat :=
  if y=x then min B (normalizedIncrement scale t j) else 0

theorem physical_read_bounds (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r) (x : Fin b)
    (S : Ledger F r) (t : Task F p r) (y : Fin b) :
    0≤physicalRead scale B j x S t y ∧ physicalRead scale B j x S t y≤B := by
  unfold physicalRead
  by_cases e : y=x
  · rw [ite_eq_left e,Rat.min_def]
    have h := normalized_increment0 scale t j
    split <;> constructor <;> grind
  · rw [ite_eq_right e]
    exact ⟨Rat.le_refl,B0⟩

def namedTest (scale : Nat) (B : Rat) (B0 : 0≤B) (j : Fin r) (x : Fin b) (negative : Bool) :
    Test F p r B :=
  ⟨physicalRead scale B j x,physical_read_bounds scale B B0 j x,negative⟩

theorem normalized_step (scale : Nat) (scale0 : 0<scale) (B : Rat) (j : Fin r)
    {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
    (S : Ledger F r) (t : Task F p r) (okay : ready P mode S t)
    (a : {x // x∈options P mode S t}) (x : Fin b) (fit : normalizedIncrement scale t j≤B) :
    ((S.usage j x:Rat)+physicalRead scale B j x S t a.val*(scale:Rat))=
      ((next P mode S t okay a).usage j x:Rat) := by
  have scaleR : (0:Rat)<(scale:Rat) := Rat.natCast_pos.mpr scale0
  change (S.usage j x:Rat)+physicalRead scale B j x S t a.val*(scale:Rat)=
    (updated S.usage a.val t.increment j x:Rat)
  by_cases e : a.val=x
  · have same := selected_increment S.usage a.val t.increment j
    rw [e] at same
    rw [e,same,Rat.natCast_add]
    unfold physicalRead
    have m : min B (normalizedIncrement scale t j)=normalizedIncrement scale t j := by
      rw [Rat.min_def]
      split <;> grind
    rw [ite_eq_left rfl,m]
    unfold normalizedIncrement
    rw [Rat.div_mul_cancel (Rat.ne_of_gt scaleR)]
  · rw [other_unmoved S.usage a.val x t.increment j (fun he => e he.symm)]
    unfold physicalRead
    rw [ite_eq_right e,Rat.zero_mul,Rat.add_zero]

namespace Program
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b} {a : Fin b}
  {stop : Ledger F r→Bool} {weight : Fin b→Rat} {positive : ∀ x,0<weight x}
  {S E : Ledger F r} {T : List (Task F p r)} {R : Run b T.length} {B : Rat}

theorem Paid.materializes_load (scale : Nat) (scale0 : 0<scale) (B : Rat) (j : Fin r)
    (x : Fin b) {tr : List (Fin b)} {u : Rat}
    (D : Paid (P:=P) (mode:=mode) (stop:=stop) (physicalRead scale B j x) S T tr E u)
    (fit : ∀ t∈T,normalizedIncrement scale t j≤B) :
    (S.usage j x:Rat)+u*(scale:Rat)=(E.usage j x:Rat) := by
  induction D with
  | finish | freeze => rw [Rat.zero_mul,Rat.add_zero]
  | move C t L okay a tr E u rest ih =>
    have a0 := normalized_step scale scale0 B j C t okay a x (fit t List.mem_cons_self)
    have a1 := ih (fun t h => fit t (List.mem_cons_of_mem _ h))
    grind

/-- Include the upper read of every actual host on the same finite
selection as any requested signed or two-mask tests. No separate
choice of placement is made to avoid the stopping flag. -/
theorem full_tiny_paid_selection (scale : Nat) (scale0 : 0<scale) (j : Fin r)
    (D : Program P mode a (capStop scale j) weight positive S T R)
    (B0 : 0≤B) (extra : List (Test F p r B)) (N K : Nat) (z : Rat)
    (z0 : 0<z) (z1 : z≤1) (large : tinyCutoff K z≤N) (tiny : B≤1/(N.log2:Rat)^3)
    (fit : ∀ t∈T,normalizedIncrement scale t j≤B)
    (start : ∀ x,S.usage j x=0)
    (hostMeans : ∀ x tr,R.Reached tr→
      ((D.score B0 (physicalRead scale B j x) (physical_read_bounds scale B B0 j x)).observed tr).2≤2)
    (extraMeans : ∀ e∈extra,∀ tr,R.Reached tr→((D.score B0 e.read e.bounded).observed tr).2≤2)
    (many : (4:Rat)*((b+extra.length:Nat):Rat)+1≤(2:Rat)^dyadicOrder N K) :
    ∃ tr,R.Reached tr ∧ Chronology.Trace P mode S T tr (D.realized tr) ∧
      (∀ x,(D.realized tr).usage j x≤4*scale) ∧
      ∀ e∈extra, ∃ u,Paid (P:=P) (mode:=mode) (stop:=capStop scale j) e.read S T tr (D.realized tr) u ∧
        (if e.negative then ((D.score B0 e.read e.bounded).observed tr).2-u
          else u-((D.score B0 e.read e.bounded).observed tr).2)<z := by
  let host := fun x : Fin b => namedTest (p:=p) (F:=F) scale B B0 j x false
  let L := (List.finRange b).map host++extra
  have every (e : Test F p r B) (yes : e∈L) (tr : List (Fin b)) (live : R.Reached tr) :
      ((D.score B0 e.read e.bounded).observed tr).2≤2 := by
    rcases List.mem_append.mp yes with old | more
    · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp old
      exact hostMeans x tr live
    · exact extraMeans e more tr live
  have amount : (4:Rat)*(L.length:Rat)+1≤(2:Rat)^dyadicOrder N K := by
    simpa only [L,List.length_append,List.length_map,List.length_finRange] using many
  obtain ⟨tr,live,placed⟩ := D.tiny_paid_selection B0 L N K z z0 large tiny every amount
  have load (x : Fin b) : (D.realized tr).usage j x≤4*scale := by
    obtain ⟨u,paid,err⟩ := placed (host x) (List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
    have edge := paid.materializes_load scale scale0 B j x fit
    have mean := hostMeans x tr live
    change u-((D.score B0 (physicalRead scale B j x) (physical_read_bounds scale B B0 j x)).observed tr).2<z at err
    have ub : u≤4 := by grind
    have fee := Rat.mul_le_mul_of_nonneg_right ub (Rat.natCast_nonneg (a:=scale))
    simp only [start x,Rat.natCast_ofNat,Rat.zero_add] at edge
    rw [edge,show (4:Rat)*(scale:Rat)=((4*scale:Nat):Rat) by push_cast; rfl] at fee
    exact Rat.natCast_le_natCast.mp fee
  have safe := (capStop_iff scale j (D.realized tr)).mpr load
  have use := (D.reached_paid tr live B0 (physicalRead scale B j a) (physical_read_bounds scale B B0 j a)).forget
  refine ⟨tr,live,used_if_not_stopped use safe,load,?_⟩
  exact fun e yes => placed e (List.mem_append_right _ yes)

end Program
end BHPT.SmallCore.BlockEligibility.Weighted
