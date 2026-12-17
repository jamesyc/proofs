module
public import BHPT.SmallCoreHeavyResidual

@[expose] public section

/-! Actual heavy-coordinate mass bounds from the literal residual
leaf ledger. No pair of heavy roles counts the same copy. -/
namespace BHPT.SmallCore.Heavy

open BipartiteCopies
variable {b r p : Nat} (G : BipartiteCopies b b p) (size : 2^r≤b)

/-- A host has one actual guest for each heavy rank. -/
def incomingStock (x : Fin b) (j : Fin r) : Nat :=
  (roleCopies G size (owner size x j) j).length

def outgoingStock (i : Fin b) (j : Fin r) : Nat :=
  (roleCopies G size i j).length

theorem incoming_at_actual_parent (x : Fin b) (j : Fin r) :
    incomingStock G size x j =
      ((List.finRange p).filter fun e => decide
        (G.left e=owner size x j ∧ G.right e=x)).length := by
  unfold incomingStock roleCopies
  rw [owner_maps]

/-- Same-class heavy rank weights fluctuate by at most h on each
actual coordinate; the aggregate host profile fluctuates by r h. -/
theorem incoming_mass_stable (ref : Fin b) (h : Nat)
    (spread : ∀ i j, outgoingStock G size i j≤outgoingStock G size ref j+h ∧
      outgoingStock G size ref j≤outgoingStock G size i j+h)
    (x : Fin b) :
    mass (List.finRange r) (incomingStock G size x) ≤
        mass (List.finRange r) (outgoingStock G size ref) + h*r ∧
      mass (List.finRange r) (outgoingStock G size ref) ≤
        mass (List.finRange r) (incomingStock G size x) + h*r := by
  have a := DegreeLedger.sum_map_le (List.finRange r) (incomingStock G size x)
    (fun j => outgoingStock G size ref j+h) (fun j _ => (spread (owner size x j) j).1)
  have c := DegreeLedger.sum_map_le (List.finRange r) (outgoingStock G size ref)
    (fun j => incomingStock G size x j+h) (fun j _ => (spread (owner size x j) j).2)
  change mass (List.finRange r) _≤mass (List.finRange r) _ at a c
  rw [mass_add,mass_const,List.length_finRange] at a c
  exact ⟨a,c⟩

/-- Integer bucket comparison for coordinate weights. -/
theorem same_weight_bin (u v width : Nat) (w0 : 0<width) (same : u/width=v/width) :
    u≤v+width ∧ v≤u+width := by
  have a := Nat.mod_add_div u width
  have c := Nat.mod_add_div v width
  rw [same] at a
  have au := Nat.mod_lt u w0
  have cv := Nat.mod_lt v w0
  omega

/-- Every selected reserve copy is a genuine leaf of the corresponding
guest/parent incidence. The chosen number of rank layers is an exact
regular factor, not just a lower bound on host degree. -/
def Capacities.firstFactor {G : BipartiteCopies b b p} {size : 2^r≤b}
    (A : Capacities G size) (d : Nat) (fits : d≤mass (List.finRange r) A.k) :
      G.Factor (fun _ => d) (fun _ => d) where
  copies := (A.keyList.take d).flatMap A.layer
  unique := A.all_layers_distinct _ (A.keyList_nodup.sublist (List.take_sublist _ _))
  leftExact := by
    intro i
    rw [A.all_left,List.length_take,A.keyList_length,Nat.min_eq_left fits]
  rightExact := by
    intro i
    rw [A.all_right,List.length_take,A.keyList_length,Nat.min_eq_left fits]

namespace PrimaryBill
variable {H : Graph b} {G : BipartiteCopies b b p} {occ : Fin b→List (Fin b)} (P : PrimaryBill H G occ)

/-- The proof's target reserve degree can be extracted exactly after
the host-internal debits, rather than normalizing to it approximately. -/
theorem target_reserve_after_internal (size : 2^r≤b) (k : Fin r→Nat) (d : Nat)
    (enough : ∀ i j,k j+(if j.val=0 then b else 0)≤(roleCopies G size i j).length)
    (fits : d≤mass (List.finRange r) k) :
    Nonempty (P.live.Factor (fun _ => d) (fun _ => d)) :=
  ⟨(P.remainingCap size k enough).firstFactor d fits⟩

end PrimaryBill
end BHPT.SmallCore.Heavy
