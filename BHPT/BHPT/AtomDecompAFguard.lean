module
public import BHPT.AtomDecompAFtoll

@[expose] public section

/-! Convert both finite spatial guards to the deterministic cardinality
inputs of the pin-bank comparison; repeated occurrences cost nothing
more than the sum of the original list widths. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat}

namespace BulkSelection
variable {P : BulkPaint v g c} {H : List (HubPlacement v g)} {A : BulkHubOffer P H}
    (M : BulkSelection A)

def guardCap (Q D s : Nat) := s+D+(Q+1)^M.radius+M.Z.length+1

theorem guard_limit {Q D s : Nat} (inc : ∀ x,(rosterIncidence H x).length≤Q)
    (degree : ∀ h∈H,(oldNeighbors M.old h.site).length≤D)
    (skel : ∀ i,(M.sk i).length≤s) (h : {h // h∈H}) :
    (guardTargets H M.old M.sk M.Z M.radius h.val).length ≤ M.guardCap Q D s := by
  unfold guardTargets guardCap
  have b := ball_hosts_card H M.radius Q h.val.guest inc
  simp only [List.length_cons,List.length_append]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (skel _) (degree _ h.property)) b)
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

end BulkSelection
namespace BulkBoard
variable {K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

theorem ban_limit (thin : B.Sparse) {a} (T : B.Entry a) :
    (T.tipLink B.supply B.bank.probability).ban.length≤3*B.radius :=
  Nat.le_trans (flatMap_length_bound (pins T.shape)
    (fun u => B.ground.banned (.inl u)) B.radius (fun _ _ => B.ball thin _))
      (Nat.mul_le_mul_right _ T.few)

theorem unit_cap {a} (T : B.Entry a) : B.amp^(pins T.shape).length≤B.amp^3 :=
  B.survey.amp_mono T.few

end BulkBoard
end BHPT.AtomPrep.PinMerge
