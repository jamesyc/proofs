module
public import BHPT.SmallCoreHeavyLedger

@[expose] public section

/-! Concentrated-block internal payment. Nonreciprocity sends every
actual unused internal edge to a legal primary, with an actual
original attached-leaf copy and no reuse of either resource. -/
namespace BHPT.SmallCore.Heavy

open BipartiteCopies

variable {b p : Nat}

def primaryTail (occ : Fin b→List (Fin b)) (e : Edge b) : Fin b :=
  if e.high∈occ e.low then e.high else e.low

def primaryHead (occ : Fin b→List (Fin b)) (e : Edge b) : Fin b :=
  SmallCore.other (primaryTail occ e) e

theorem primary_tail_incident (occ : Fin b→List (Fin b)) (e : Edge b) :
    endpoint e (primaryTail occ e) := by
  unfold primaryTail
  split
  · exact .inr rfl
  · exact .inl rfl

theorem primary_head_avoids_core (occ : Fin b→List (Fin b))
    (noSwap : ∀ {x y},x≠y→y∈occ x→x∉occ y) (e : Edge b) :
    primaryHead occ e∉occ (primaryTail occ e) := by
  unfold primaryHead primaryTail
  split
  · rename_i h
    simpa only [SmallCore.other,ite_eq_right e.low_ne_high.symm] using noSwap e.low_ne_high h
  · rename_i h
    simpa [SmallCore.other] using h

def primaryCopies (G : BipartiteCopies b b p) (x : Fin b) : List (Fin p) :=
  (List.finRange p).filter fun e => decide (G.left e=x ∧ G.right e=x)

theorem primaryCopies_mem (G : BipartiteCopies b b p) (x : Fin b) (e : Fin p) :
    e∈primaryCopies G x ↔ G.left e=x ∧ G.right e=x := by simp [primaryCopies]

theorem primaryTail_count (H : Graph b) (occ : Fin b→List (Fin b)) (x : Fin b) :
    (bucket H.edges (primaryTail occ) x).length≤H.degree x := by
  apply List.Nodup.length_le_of_subset (H.nodup.filter _)
  intro e has
  have eq := ((mem_bucket ..).mp has).2
  have h := primary_tail_incident occ e
  rw [eq] at h
  exact List.mem_filter.mpr ⟨((mem_bucket ..).mp has).1,decide_eq_true h⟩

theorem complete_degree_bound (H : Graph b) (x : Fin b) : H.degree x≤b:= by
  have h : H.degree x≤(Edge.graphComplete b).degree x := by
    apply List.Nodup.length_le_of_subset (H.nodup.filter _)
    intro e has
    exact List.mem_filter.mpr ⟨Edge.mem_complete e,(List.mem_filter.mp has).2⟩
  rw [SmallCore.complete_degree] at h
  omega

structure PrimaryBill (H : Graph b) (G : BipartiteCopies b b p) (occ : Fin b→List (Fin b)) where
  pay : {e // e∈H.edges} → Fin p
  exactGuest : ∀ e,G.left (pay e)=primaryTail occ e.val
  exactParent : ∀ e,G.right (pay e)=primaryTail occ e.val
  noReuse : ∀ {e f},pay e=pay f→e=f
  headFree : ∀ e,primaryHead occ e∉occ (primaryTail occ e)

theorem pay_primary (H : Graph b) (G : BipartiteCopies b b p) (occ : Fin b→List (Fin b))
    (noSwap : ∀ {x y},x≠y→y∈occ x→x∉occ y)
    (available : ∀ x,b≤(primaryCopies G x).length) : Nonempty (PrimaryBill H G occ) := by
  obtain ⟨f,fits,inj⟩ := assign_by_buckets H.edges (primaryTail occ) (primaryCopies G)
    (fun _ => (List.nodup_finRange _).filter _)
    (fun {_ _ _} ha hb => ((primaryCopies_mem ..).mp ha).1.symm.trans ((primaryCopies_mem ..).mp hb).1)
    (fun x => Nat.le_trans (primaryTail_count H occ x) (Nat.le_trans (complete_degree_bound H x) (available x)))
  exact ⟨⟨f,(fun e => ((primaryCopies_mem ..).mp (fits e)).1),
    (fun e => ((primaryCopies_mem ..).mp (fits e)).2),inj,primary_head_avoids_core occ noSwap⟩⟩

namespace PrimaryBill
variable {H : Graph b} {G : BipartiteCopies b b p} {occ : Fin b→List (Fin b)} (P : PrimaryBill H G occ)

def spent : List (Fin p) := H.edges.attach.map P.pay

theorem spent_nodup : P.spent.Nodup := by
  have actual : (H.edges.attach.map Subtype.val).Nodup := by rw [List.attach_map_subtype_val]; exact H.nodup
  have nd := List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) actual
  exact List.pairwise_map.mpr (nd.imp (fun ne eq => ne (P.noReuse eq)))

theorem every_spent_primary (e : Fin p) (paid : e∈P.spent) : G.left e=G.right e := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp paid
  exact (P.exactGuest u).trans (P.exactParent u).symm

theorem primary_heads_distinct {e f : {e // e∈H.edges}}
    (tail : primaryTail occ e.val=primaryTail occ f.val)
    (head : primaryHead occ e.val=primaryHead occ f.val) : e=f := by
  have a := SmallCore.other_recovers (primaryTail occ e.val) e.val (primary_tail_incident occ e.val)
  have c := SmallCore.other_recovers (primaryTail occ f.val) f.val (primary_tail_incident occ f.val)
  apply Subtype.ext
  calc
    e.val = Edge.ofDistinct _ _ _ := a.symm
    _ = Edge.ofDistinct _ _ _ := by congr 1 <;> assumption
    _ = f.val := c

/-- Internal payout does not spend any non-primary heavy-role copy. -/
theorem no_other_role_spent {r : Nat} (size : 2^r≤b) (i : Fin b) (j : Fin r)
    (nz : 0<j.val) (e : Fin p) (copy : e∈roleCopies G size i j) : e∉P.spent := by
  intro paid
  have s := P.every_spent_primary e paid
  obtain ⟨a,c⟩ := (roleCopies_mem G size i j e).mp copy
  rw [a,c] at s
  have n : 0<r := Nat.lt_trans nz j.isLt
  have zero := translate_zero size i n
  have jZero := translate_role_inj size i (zero.trans s)
  have h := congrArg Fin.val jZero
  change 0=j.val at h
  omega

end PrimaryBill
end BHPT.SmallCore.Heavy
