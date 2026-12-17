module
public import BHPT.SmallCoreBlockMean

@[expose] public section

/-! A genuine homogeneous size bucket supplies the original diffuse
owner construction with its size, core and maximum local pile bounds.
The block mean is taken from the original indexed family. -/
namespace BHPT.SmallCore.DiffuseOwner
open SafePairs BlockEligibility SampleFactorial.Tickets

def sizeClass (F : Family b) (ρ : Rat) (n : Nat) (i : Fin b) : Int :=
  (((F i).size:Rat)/(ρ*(n:Rat))).floor

theorem size_band (F : Family b) (ρ : Rat) (n : Nat) (w0 : 0<ρ*(n:Rat))
    (k : Int) (classify : ∀ i,sizeClass F ρ n i=k) (i : Fin b) :
    (k:Rat)*(ρ*(n:Rat))≤((F i).size:Rat) ∧
      ((F i).size:Rat)<((k:Rat)+1)*(ρ*(n:Rat)) := by
  have lo := Rat.floor_le (((F i).size:Rat)/(ρ*(n:Rat)))
  have hi := Rat.lt_floor_add_one (((F i).size:Rat)/(ρ*(n:Rat)))
  change ((sizeClass F ρ n i):Rat)≤_ at lo
  rw [Rat.intCast_add,Rat.intCast_one] at hi
  change _<((sizeClass F ρ n i):Rat)+1 at hi
  rw [classify i] at lo hi
  have l := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt w0)
  have h := Rat.mul_lt_mul_of_pos_right hi w0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt w0)] at l h
  exact ⟨l,h⟩

theorem exactMean_ge (F : Family b) (b0 : 0<b) (x : Rat)
    (lo : ∀ i,x≤((F i).size:Rat)) : x≤exactMean F := by
  have h := rowMass_le (List.finRange b) (fun _ => x) (fun i => ((F i).size:Rat))
    (fun i _ => lo i)
  rw [rowMass_const, exact_mean_weights, List.length_finRange, ←exact_mean_total F b0, Rat.mul_comm (b:Rat)] at h
  exact Rat.le_of_mul_le_mul_right h (Rat.natCast_pos.mpr b0)

theorem exactMean_le (F : Family b) (b0 : 0<b) (x : Rat)
    (hi : ∀ i,((F i).size:Rat)≤x) : exactMean F≤x := by
  have h := rowMass_le (List.finRange b) (fun i => ((F i).size:Rat)) (fun _ => x)
    (fun i _ => hi i)
  rw [rowMass_const, exact_mean_weights, List.length_finRange, ←exact_mean_total F b0, Rat.mul_comm (b:Rat)] at h
  exact Rat.le_of_mul_le_mul_right h (Rat.natCast_pos.mpr b0)

theorem size_near_exactMean (F : Family b) (ρ : Rat) (n : Nat) (b0 : 0<b)
    (w0 : 0<ρ*(n:Rat)) (k : Int) (classify : ∀ i,sizeClass F ρ n i=k) :
    ∀ i,exactMean F - ρ*(n:Rat)≤((F i).size:Rat) ∧
      ((F i).size:Rat)≤exactMean F + ρ*(n:Rat) := by
  have band := size_band F ρ n w0 k classify
  have lo := exactMean_ge F b0 ((k:Rat)*(ρ*(n:Rat))) (fun i => (band i).1)
  have hi := exactMean_le F b0 (((k:Rat)+1)*(ρ*(n:Rat))) (fun i => Rat.le_of_lt (band i).2)
  rw [Rat.add_mul,Rat.one_mul] at hi
  intro i
  have h := band i
  rw [Rat.add_mul,Rat.one_mul] at h
  grind

theorem prepare_threshold_of_size_class (F : Family b) (n : Nat) (ρ : Rat) (k : Int)
    (n4 : 4≤n) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/400000) (bLarge : ownerCutoff≤b)
    (classify : ∀ i,sizeClass F ρ n i=k)
    (minGuest : ∀ i,(n:Rat)/2≤((F i).size:Rat))
    (maxGuest : ∀ i,(F i).size≤2*n)
    (coreSmall : ∀ i,((F i).coreCount:Rat)≤(n:Rat)/8)
    (diffuse : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤ρ*(n:Rat)) :
    ∃ C : Prepared F (exactMean F) ρ, ((1:Rat)/20*exactMean F)*(b:Rat)≤aboveTotal F C.threshold := by
  have b0 : 0<b := by unfold ownerCutoff at bLarge; omega
  have n4' : (4:Rat)≤(n:Rat) := Rat.natCast_le_natCast.mpr n4
  have np : 0<(n:Rat) := by grind
  have bn := Rat.mul_pos ρ0 np
  have meansLo := exactMean_ge F b0 ((n:Rat)/2) minGuest
  have near := size_near_exactMean F ρ n b0 bn k classify
  have smallWidth := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt np)
  have m2 : ∀ i,2≤(F i).size := by
    intro i
    apply Rat.natCast_le_natCast.mp
    have bound := minGuest i
    change (2:Rat) ≤ ((F i).size:Rat)
    grind
  apply prepare_threshold F (2*n) (exactMean F) ρ (by grind) (Rat.le_of_lt ρ0) ρtiny bLarge m2 maxGuest
  · intro i
    have h := (near i).2
    grind
  · intro i
    have lo := minGuest i
    obtain ⟨r,hr⟩ := core_root (F i) (m2 i)
    have eq := (F i).core_edge_count hr
    have small := Rat.natCast_le_natCast.mpr (show (F i).coreGraph.edges.length≤(F i).coreCount by omega)
    have h := coreSmall i
    grind
  · intro i u hu
    have h := diffuse i u hu
    have g : (n:Rat)≤2*exactMean F := by grind
    have m := Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt ρ0)
    grind

theorem prepare_of_size_class (F : Family b) (n : Nat) (ρ : Rat) (k : Int)
    (n4 : 4≤n) (ρ0 : 0<ρ) (ρtiny : ρ≤(1:Rat)/400000) (bLarge : ownerCutoff≤b)
    (classify : ∀ i,sizeClass F ρ n i=k)
    (minGuest : ∀ i,(n:Rat)/2≤((F i).size:Rat))
    (maxGuest : ∀ i,(F i).size≤2*n)
    (coreSmall : ∀ i,((F i).coreCount:Rat)≤(n:Rat)/8)
    (diffuse : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤ρ*(n:Rat)) :
    Nonempty (Prepared F (exactMean F) ρ) := by
  obtain ⟨C,_⟩ := prepare_threshold_of_size_class F n ρ k n4 ρ0 ρtiny bLarge classify minGuest
    maxGuest coreSmall diffuse
  exact ⟨C⟩

end BHPT.SmallCore.DiffuseOwner
