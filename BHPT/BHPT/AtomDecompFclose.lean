module
public import BHPT.AtomDecompFpay

@[expose] public section

namespace BHPT.AtomPrep.Parity.Batch
open Decomp PathCase LeafRoster

variable {g n : Nat} {F : Family g} (W : Batch F)
  {B : (i : Fin g)→BarePacking (W.family i)} {C : Plans B}
  (A : Exterior C n) (V : W.Ports A)

/-- Repeated parents cost at most two copies of each guest, even in
a star. Counting the lifted owner names is enough for the sweep. -/
theorem parent_bound (x : Fin (hostOrder n)) (owners : List (Fin g))
    (all : ∀ i t,t∈(W.rows i).gone→
       A.image i ((W.rows i).number ((W.rows i).parent t))=x→i∈owners) :
    (W.roster A V).parentCount x≤2*owners.length := by
  unfold LeafRoster.parentCount
  rw [List.countP_eq_length_filter]
  let L : List (Site (F:=F)) := owners.flatMap fun i =>
    (W.rows i).gone.map (Sigma.mk i)
  have size : L.length≤2*owners.length := by
    unfold L
    rw [List.length_flatMap]
    exact sum_bounded _ _ _ (by
      intro i _
      rw [List.length_map]
      exact (W.rows i).cap)
  refine Nat.le_trans ?_ size
  apply inject_bound ((List.nodup_finRange _).filter _) L (fun k s => W.ids.get k=s)
  · intro k m
    have paid := eq_of_beq (List.mem_filter.mp m).2
    have h := W.mem_ids.mp (W.ids.get_mem k)
    exact ⟨W.ids.get k,List.mem_flatMap.mpr
      ⟨_,all _ _ h paid,List.mem_map.mpr ⟨_,h,rfl⟩⟩,rfl⟩
  · exact fun _ _ _ _ _ _ e f => get_inj W.ids_distinct (e.trans f.symm)

/-- The actual source-side obligation. A supplied target selection,
the joint candidate count at the genuine residual, and a closing
procedure for *these* after-parity graph receipts suffice. -/
theorem parity_then_paths (stay : W.Clear (C:=C))
    (pending : List (Fin (hostOrder n) × Fin (hostOrder n)))
    {orient : Edge (hostOrder n)→Bool}
    (choice : (W.roster A V).TargetSelection A.residual orient)
    (PC q z : Nat) (mass : W.ids.length < (z+1)*q)
    (room : hostOrder n+4*(PC+2) ≤ W.ids.length)
    (parent : ∀ x,(W.roster A V).parentCount x ≤ PC)
    (joint : ∀ a b,(W.roster A V).apart a b →
      4+2*(PC+q+1)+z < ((W.roster A V).jointCandidates A.residual a b).length)
    (paths : ∀ R : BReceipt (L:=W.roster A V) (H:=A.residual) pending PC q,
      Nonempty (PaidCrops (W.after A V R))) :
    Nonempty (Packing n F) := by
  obtain ⟨R⟩ := pay_real_parity choice pending 2 PC q z mass room
    (W.guest_bound A V) parent joint
  obtain ⟨P⟩ := paths R
  exact ⟨W.finish A V R P stay⟩

end BHPT.AtomPrep.Parity.Batch
