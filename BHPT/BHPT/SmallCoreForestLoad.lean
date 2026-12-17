module
public import BHPT.SmallCoreForestPalette
public import BHPT.SmallCoreCapacity

@[expose] public section

/-! Incidence is charged as the original degree at insertion, including
edges not yet realized. This is an upper envelope, not a count of just
the already paid edge endpoints. -/
namespace BHPT.SmallCore

def forestLoad (A : List (Fin w × Nat)) (a : Fin w) : Nat :=
  mass A (fun row => if row.1=a then row.2 else 0)

theorem forestLoad_mass (A : List (Fin w × Nat)) :
    Series (forestLoad A)=mass A Prod.snd := by
  induction A with
  | nil =>
    change Series (fun _ : Fin w => 0)=0
    simp [series_const]
  | cons row rows ih =>
    change Series (fun a => (if row.1=a then row.2 else 0)+forestLoad rows a) =
      row.2+mass rows Prod.snd
    rw [series_add,series_point,ih]

def busyForest (A : List (Fin w × Nat)) (threshold : Nat) : List (Fin w) :=
  (List.finRange w).filter (fun a => decide (threshold≤forestLoad A a))

theorem busyForest_count (A : List (Fin w × Nat)) (threshold : Nat) :
    threshold*(busyForest A threshold).length ≤ mass A Prod.snd := by
  have hlo : mass (busyForest A threshold) (fun _ => threshold)≤
      mass (busyForest A threshold) (forestLoad A) := by
    apply DegreeLedger.sum_map_le
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  have hhi : mass (busyForest A threshold) (forestLoad A)≤Series (forestLoad A) := by
    have eq : mass (List.finRange w) (forestLoad A)=Series (forestLoad A) := by
      simp [mass,Series,List.finRange,List.map_ofFn,Function.comp_def]
    rw [←eq]
    unfold mass busyForest
    rw [DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun _ _ => by split <;> omega)
  rw [mass_const] at hlo
  rw [forestLoad_mass] at hhi
  exact Nat.le_trans hlo hhi

/-- Refuse labels already at the threshold. The added original degree
can be as large as the additive headroom, without overshooting. -/
theorem forestLoad_insert (A : List (Fin w × Nat)) (a : Fin w) (deg threshold headroom : Nat)
    (prior : ∀ y, forestLoad A y≤threshold+headroom)
    (fresh : a∉busyForest A threshold) (low : deg≤headroom) :
    ∀ y, forestLoad ((a,deg)::A) y≤threshold+headroom := by
  intro y
  have last := prior y
  change (if a=y then deg else 0)+forestLoad A y ≤ threshold+headroom
  by_cases same : a=y
  · subst y
    have lt : forestLoad A a<threshold := by
      by_cases h : threshold≤forestLoad A a
      · exact False.elim (fresh (List.mem_filter.mpr ⟨List.mem_finRange a,decide_eq_true h⟩))
      · omega
    simp only [ite_true]
    omega
  · simpa only [ite_eq_right same,Nat.zero_add] using last

def forestCharges (G : Graph v) (L : List (Fin v)) (image : Fin v → Fin w) :
    List (Fin w × Nat) :=
  L.map fun x => (image x,G.degree x)

/-- Charge actual distinct original vertices, not repeated appearances of
an original vertex in multiple scheduling views. -/
theorem forestCharges_mass (G : Graph v) (L : List (Fin v)) (image : Fin v → Fin w)
    (nd : L.Nodup) : mass (forestCharges G L image) Prod.snd≤2*G.edges.length := by
  let R := (List.finRange v).filter (fun x => decide (x∈L))
  have rnd : R.Nodup := (List.nodup_finRange v).filter _
  have perm : L.Perm R := by
    apply (List.perm_ext_iff_of_nodup nd rnd).2
    intro x
    simp [R,List.mem_finRange]
  have bound : (R.map G.degree).sum≤((List.finRange v).map G.degree).sum := by
    unfold R
    rw [DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun _ _ => by split <;> omega)
  have exactSum := G.degree_sum (List.finRange v) (List.nodup_finRange v)
    (fun e _ => ⟨List.mem_finRange e.low,List.mem_finRange e.high⟩)
  rw [exactSum] at bound
  have sumPerm {X Y : List (Fin v)} (h : X.Perm Y) : (X.map G.degree).sum=(Y.map G.degree).sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.map_cons,List.sum_cons]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have massEq : (L.map G.degree).sum=(R.map G.degree).sum := sumPerm perm
  simpa [forestCharges,mass,List.map_map,Function.comp_def,massEq] using bound

end BHPT.SmallCore
