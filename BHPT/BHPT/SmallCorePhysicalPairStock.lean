module
public import BHPT.SmallCoreRoundedShares
public import BHPT.SmallCoreChunkPayment
public import BHPT.SmallCoreRegularCycleRemainder

@[expose] public section

/-! Derive a pair's first debit from the actual missing cross edges,
so exact terminal first and second budgets consume the real stock. -/
namespace BHPT.SmallCore.BipartiteCopies.Prescribed

variable {b : Nat}

def trans (L : Fin b→Fin b→Prop) : Fin b→Fin b→Prop := fun x y => L y x

noncomputable def missingMass (L : Fin b→Fin b→Prop) : Nat :=
  mass (List.finRange b) (fun y => (forbiddenSide L y).length)

theorem pair_stock (L : Fin b→Fin b→Prop) :
    mass (List.finRange b) (fun y => (palette L y).length)+missingMass L=b*b := by
  rw [missingMass,←mass_add]
  have eq : (fun y => (palette L y).length+(forbiddenSide L y).length)=(fun _ => b) :=
    funext (palette_size L)
  rw [eq,mass_const,List.length_finRange]

theorem missing_transpose (L : Fin b→Fin b→Prop) : missingMass (trans L)=missingMass L := by
  classical
  have h := mass_filter_count (List.finRange b) (List.finRange b)
    (fun x y => decide (¬L x y))
  change missingMass (trans L)=missingMass L at h
  exact h

theorem missing_le (L : Fin b→Fin b→Prop) (F : Nat)
    (bound : ∀ y,(forbiddenSide L y).length≤F) : missingMass L≤F*b := by
  have cap := DegreeLedger.sum_map_le (List.finRange b)
    (fun y => (forbiddenSide L y).length) (fun _ => F) (fun y _ => bound y)
  change missingMass L≤mass (List.finRange b) (fun _ => F) at cap
  rwa [mass_const,List.length_finRange] at cap

/-- If the actual missing stock is charged to the first side, the
native palette mass is its original exact corrected pair demand. -/
theorem native_pair_bill (L : Fin b→Fin b→Prop) (f s : Nat)
    (complementary : f+s=b) (nonneg : missingMass L≤b*f) :
    (b*f-missingMass L)+b*s=mass (List.finRange b) (fun y => (palette L y).length) := by
  have total := pair_stock L
  have eq := congrArg (fun i : Nat => b*i) complementary
  rw [Nat.mul_add] at eq
  omega

theorem clean_stock (L : Fin b→Fin b→Prop) (full : ∀ a z,L a z) : missingMass L=0 := by
  classical
  have eq : (fun y => (forbiddenSide L y).length)=(fun _ => 0) := by
    funext y
    unfold forbiddenSide
    have z : (List.finRange b).filter (fun x => decide (¬L x y))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x h
      exact (of_decide_eq_true (List.mem_filter.mp h).2) (full x y)
    rw [z]
    rfl
  rw [missingMass,eq,mass_const,Nat.zero_mul]

end BHPT.SmallCore.BipartiteCopies.Prescribed

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native
open BipartiteCopies.Prescribed
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def pairAvailable (H : Graph (m+1+p)) (i j : Fin Z.l) :
    Fin (width n R)→Fin (width n R)→Prop :=
  fun x y => H.Adj ((Z.regLoc i).toFun x) ((Z.regLoc j).toFun y)

theorem same_pair_missing (H : Graph (m+1+p)) (i j : Fin Z.l) :
    missingMass (Z.pairAvailable H i j)=missingMass (Z.pairAvailable H j i) := by
  have t : Z.pairAvailable H i j=trans (Z.pairAvailable H j i) := by
    funext a b
    apply propext
    exact ⟨H.adj_symm,H.adj_symm⟩
  rw [t,missing_transpose]

theorem from_real_pair_stock (H : Graph (m+1+p)) (i j : Fin Z.l) (f s : Nat)
    (eq : f+s=width n R) (paid : missingMass (Z.pairAvailable H i j)≤width n R*f) :
    (width n R*f-missingMass (Z.pairAvailable H i j))+width n R*s=
      mass (List.finRange (width n R)) (fun y => (palette (Z.pairAvailable H i j) y).length) :=
  native_pair_bill _ f s eq paid

end BHPT.SmallCore.Regular.Layout
