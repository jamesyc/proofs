module
public import BHPT.SmallCoreHeavyInternal

@[expose] public section

/-! Original-copy accounting after concentrated internal payment.
Only the primary coordinate can lose copies, and each original
primary loses at most one copy per incident internal edge. -/
namespace BHPT.SmallCore.Heavy

open BipartiteCopies
variable {b r p : Nat}

private theorem map_index_list (L : List α) : (List.finRange L.length).map L.get=L := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem role_count_after_restrict (G : BipartiteCopies b b p) (size : 2^r≤b)
    (L : List (Fin p)) (i : Fin b) (j : Fin r) :
    (roleCopies (G.restrict L) size i j).length=
      (L.filter fun e => decide (G.left e=i ∧ G.right e=translated size i j)).length := by
  unfold roleCopies
  let q := fun e => decide (G.left e=i ∧ G.right e=translated size i j)
  have eq : (L.filter q).length=(((List.finRange L.length).map L.get).filter q).length := by
    rw [map_index_list L]
  change _=(L.filter q).length
  rw [eq,List.filter_map,List.length_map]
  rfl

namespace PrimaryBill
variable {H : Graph b} {G : BipartiteCopies b b p} {occ : Fin b→List (Fin b)}
  (P : PrimaryBill H G occ)

def available : List (Fin p) := Hall.without (List.finRange p) P.spent

def live : BipartiteCopies b b P.available.length := G.restrict P.available

theorem available_keeps_original (e : Fin p) : e∈P.available ↔ e∉P.spent := by simp [available]

theorem paid_primary_count (i : Fin b) :
    (P.spent.filter fun e => decide (G.left e=i)).length≤b := by
  rw [spent,List.filter_map,List.length_map]
  have h : ((fun e => decide (G.left e=i)) ∘ P.pay) =
      (fun e => decide (primaryTail occ e.val=i)) := by
    funext e
    simp only [Function.comp_apply,P.exactGuest]
  rw [h]
  have idx : (H.edges.attach.filter (fun e => decide (primaryTail occ e.val=i))).length =
    (bucket H.edges (primaryTail occ) i).length := by
    unfold bucket
    have eq : (H.edges.attach.map Subtype.val)=H.edges := List.attach_map_subtype_val H.edges
    have h := congrArg (fun L => (L.filter (fun e => decide (primaryTail occ e=i))).length) eq
    rw [List.filter_map,List.length_map] at h
    exact h
  exact Nat.le_trans (by rw [idx]; exact primaryTail_count H occ i) (complete_degree_bound H i)

theorem liveRole_count (size : 2^r≤b) (i : Fin b) (j : Fin r) :
    (roleCopies P.live size i j).length =
      (Hall.without (roleCopies G size i j) P.spent).length := by
  rw [live,role_count_after_restrict]
  unfold available roleCopies Hall.without
  rw [List.filter_filter,List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  exact Bool.and_comm _ _

theorem liveRole_other (size : 2^r≤b) (i : Fin b) (j : Fin r) (nz : 0<j.val) :
    (roleCopies P.live size i j).length=(roleCopies G size i j).length := by
  rw [P.liveRole_count size i j,Hall.without]
  have same : (roleCopies G size i j).filter (fun e => decide (e∉P.spent))=roleCopies G size i j :=
    List.filter_eq_self.mpr (fun e mem => decide_eq_true (P.no_other_role_spent size i j nz e mem))
  rw [same]

theorem liveRole_lower (size : 2^r≤b) (i : Fin b) (j : Fin r) :
    (roleCopies G size i j).length ≤ (roleCopies P.live size i j).length+b := by
  let A := roleCopies G size i j
  let B := A.filter (fun e => decide (e∈P.spent))
  have nd : B.Nodup := ((List.nodup_finRange _).filter _).filter _
  have sub : B⊆P.spent.filter (fun e => decide (G.left e=i)) := by
    intro e em
    have h := List.mem_filter.mp em
    exact List.mem_filter.mpr ⟨of_decide_eq_true h.2,
      decide_eq_true ((roleCopies_mem G size i j e).mp h.1).1⟩
  have cost := Nat.le_trans (nd.length_le_of_subset sub) (P.paid_primary_count i)
  have split := Graph.length_filter_split A (fun e => decide (e∈P.spent))
  have rest : (A.filter fun e => !decide (e∈P.spent))=Hall.without A P.spent := by
    unfold Hall.without
    apply List.filter_congr
    intro e _
    by_cases h : e∈P.spent <;> simp [h]
  rw [rest] at split
  change B.length+(Hall.without A P.spent).length=A.length at split
  rw [P.liveRole_count size i j]
  change A.length≤(Hall.without A P.spent).length+b
  omega

/-- Construct exact native factors after real internal payments, given
the coordinate minima. Only the primary minimum is reduced by b. -/
def remainingCap (size : 2^r≤b) (k : Fin r→Nat)
    (enough : ∀ i j,k j+(if j.val=0 then b else 0)≤(roleCopies G size i j).length) :
    Capacities P.live size where
  k := k
  fits := by
    intro i j
    have h := enough i j
    by_cases j0 : j.val=0
    · rw [ite_eq_left j0] at h
      have s := P.liveRole_lower size i j
      omega
    · rw [ite_eq_right j0,Nat.add_zero] at h
      rwa [P.liveRole_other size i j (by omega)]

theorem regular_reserve_after_internal (size : 2^r≤b) (k : Fin r→Nat)
    (enough : ∀ i j,k j+(if j.val=0 then b else 0)≤(roleCopies G size i j).length) :
    Nonempty (P.live.Factor (fun _ => mass (List.finRange r) k) (fun _ => mass (List.finRange r) k)) :=
  ⟨(P.remainingCap size k enough).nativeFactor⟩

end PrimaryBill
end BHPT.SmallCore.Heavy
