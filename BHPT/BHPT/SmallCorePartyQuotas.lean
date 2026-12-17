module
public import BHPT.SmallCorePartnerParty

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}

namespace Party

theorem incidence {w : Nat} (L : List (Fin w)) (nd : L.Nodup)
    (E : List (Edge w)) :
    mass L (fun x => (debitTargets E x).length) ≤ 2*E.length := by
  simp only [debitTargets,List.length_map]
  rw [mass_filter_count L E (fun x e => decide (x=e.low ∨ x=e.high)),←mass_const E 2]
  apply DegreeLedger.sum_map_le
  intro e _
  have h : L.filter (fun x => decide (x=e.low ∨ x=e.high)) ⊆ [e.low,e.high] := by
    intro x xm
    simpa using of_decide_eq_true (List.mem_filter.mp xm).2
  exact List.Nodup.length_le_of_subset (nd.filter _) h

variable (P : List (Z.Party t))
abbrev spent := P.flatMap (fun a => a.b.old)
abbrev duty := P.flatMap (fun a => a.b.tails)
abbrev waiting (y : Fin (m+1+p)) := (bucket (duty P) id y).length
abbrev crowded := Z.dedicatedLabels.filter
  (fun y => decide (2*t≤(debitTargets (spent P) y).length))
abbrev loaded := Z.dedicatedLabels.filter
  (fun y => decide (n≤100*waiting P y))
abbrev ban := crowded P++loaded P

theorem paid_total : (spent P).length≤t*P.length := by
  rw [spent,List.length_flatMap,←mass_const P t]
  exact DegreeLedger.sum_map_le P _ _ (fun a _ => a.edges)

theorem due_total (input : SortedInput F n m) : (duty P).length≤n*P.length := by
  rw [duty,List.length_flatMap,←mass_const P n]
  apply DegreeLedger.sum_map_le
  intro a _
  have cap := a.b.pending_and_old
  rw [a.tree] at cap
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq cap) (input.bounded _))

theorem crowded_bound (t0 : 0<t) : (crowded P).length≤P.length := by
  have low : 2*t*(crowded P).length≤mass (crowded P)
      (fun x => (debitTargets (spent P) x).length) := by
    rw [←mass_const]
    exact DegreeLedger.sum_map_le _ _ _ (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  have up := incidence (crowded P) (Z.dedicated_nodup.filter _) (spent P)
  have endp := Nat.le_trans (Nat.le_trans low up) (Nat.mul_le_mul_left 2 (paid_total P))
  rw [←Nat.mul_assoc 2 t P.length] at endp
  exact Nat.le_of_mul_le_mul_left endp (by omega)

theorem loaded_bound (n0 : 0<n) (input : SortedInput F n m) : (loaded P).length≤100*P.length := by
  have low : n*(loaded P).length≤mass (loaded P) (fun x => 100*waiting P x) := by
    rw [←mass_const]
    exact DegreeLedger.sum_map_le _ _ _ (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  unfold waiting at low
  rw [mass_scale,mass_bucket _ (Z.dedicated_nodup.filter _)] at low
  have endp := Nat.le_trans low (Nat.mul_le_mul_left _ (Nat.le_trans
    (List.length_filter_le _ _) (due_total P input)))
  rw [Nat.mul_left_comm 100 n] at endp
  exact Nat.le_of_mul_le_mul_left endp n0

theorem ban_bound (n0 : 0<n) (t0 : 0<t) (input : SortedInput F n m) :
    (ban P).length≤101*P.length := by
  rw [ban,List.length_append]
  have := crowded_bound P t0
  have := loaded_bound P n0 input
  omega

theorem pivot_bound (input : SortedInput F n m) (nd : (P.map Party.i).Nodup)
    {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (debitTargets (spent P) (activeHost p x)).length≤4*t := by
  have step : (debitTargets (spent P) (activeHost p x)).length ≤
      t*(bucket (P.map Party.i) (slot F m) x).length := by
    clear nd
    induction P with
    | nil => simp [spent,debitTargets,bucket]
    | cons a P ih =>
      rw [show spent (a::P)=a.b.old++spent P from rfl,debit_targets_add,List.length_append]
      by_cases eq : slot F m a.i=x
      · have cost := a.cost (activeHost p x)
        simp only [bucket,List.map_cons,List.filter_cons,decide_eq_true_eq,ite_eq_left eq,
          List.length_cons,Nat.mul_add,Nat.mul_one]
        unfold bucket at ih
        omega
      rw [a.pivot_only xm eq]
      simpa [bucket,eq] using ih
  have sub : bucket (P.map Party.i) (slot F m) x ⊆
      (List.finRange g).filter (fun i => decide (slot F m i=x)) :=
    fun _ h => List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp h).2⟩
  rw [Nat.mul_comm 4]
  exact Nat.le_trans step (Nat.mul_le_mul_left _
    (Nat.le_trans (List.Nodup.length_le_of_subset (nd.filter _) sub) (input.four x)))

end Party
end BHPT.SmallCore.Regular.Layout
