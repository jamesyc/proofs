module
public import BHPT.SmallCoreExceptionalHeavyTracedMarch

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.DonorMeters
open Assisted DiffuseOwner Regular.Layout.SpreadMarch
variable {w : Nat} {T : Tree} {G : Graph w} {live : List (Fin T.order)}

theorem incidence_all_core_le_degree (T : Tree) (u : Fin T.order) :
    incidenceCost T T.coreLabels u≤T.coreGraph.degree u := by
  classical
  unfold incidenceCost
  apply AtomPrep.Decomp.neighbors_le_degree
  · exact ((List.nodup_finRange _).filter _).filter _
  · intro z zm
    exact of_decide_eq_true (List.mem_filter.mp zm).2

/-- The prospective degree ledger covers any physical palette at a donor,
including edges not yet paid when that donor was originally installed. -/
theorem paid_targets_le_core_degree_book
    (f : PartialEmbedding T.graph G live) (core : live⊆T.coreLabels)
    (Q W : List (Fin w)) (owner : Edge T.order→Bool) {x : Fin w} (xm : x∈W) :
    (targetsInto (f.payment owner) Q x).length≤
      forestLoad (prepay f W T.coreGraph.degree) x := by
  apply Nat.le_trans (paid_targets_le_original_charge f core Q W T.coreLabels owner
    (fun u hm _=>core hm) xm)
  simp only [forestLoad,prepay,mass,List.map_map]
  apply DegreeLedger.sum_map_le
  intro u _
  change (if f.image u=x then incidenceCost T T.coreLabels u else 0)≤
    (if f.image u=x then T.coreGraph.degree u else 0)
  split
  · exact incidence_all_core_le_degree T u
  · exact Nat.le_refl _

theorem scaled_head_degree_column
    (f : PartialEmbedding T.graph G live) (core : live⊆T.coreLabels)
    (Q W : List (Fin w)) (own : Edge T.order→Bool) {x : Fin w} (xm : x∈Q) (k : Nat)
    (small : ∀ u∈live,f.image u∈Q→k*T.coreGraph.degree u≤tipCount T u) :
    k*(targetsInto (f.payment own) W x).length≤forestLoad (prepay f Q (tipCount T)) x := by
  apply Nat.le_trans (Nat.mul_le_mul_left k (paid_targets_le_core_degree_book f core W Q own xm))
  simp only [forestLoad,prepay,mass,List.map_map]
  have dist {α : Type} (l : List α) (f : α→Nat) :
      k*(l.map f).sum=(l.map (fun a=>k*f a)).sum := by
    induction l with
    | nil => simp
    | cons u us ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]
  rw [dist]
  apply DegreeLedger.sum_map_le
  intro u um
  change k*(if f.image u=x then T.coreGraph.degree u else 0)≤(if f.image u=x then tipCount T u else 0)
  by_cases e : f.image u=x
  · simp only [e,ite_true]
    exact small u (List.mem_filter.mp um).1 (e.symm ▸ xm)
  · simp [e]

theorem scaled_head_original_row (r : PhysicalCreditRow Q)
    (W : List (Fin w)) {x : Fin w} (xm : x∈Q) (k : Nat)
    (paidScale : ∀ u∈r.roster,k*r.tree.coreGraph.degree u≤tipCount r.tree u) :
    k*(targetsInto r.debit W x).length≤forestLoad (prepay r.map Q (tipCount r.tree)) x :=
  scaled_head_degree_column r.map r.core Q W _ xm k
    (fun u hu hQ=>paidScale u (r.visible u hu hQ))

theorem scaled_head_original_ledger {Q : List (Fin w)}
    (rows : List (PhysicalCreditRow Q)) (W : List (Fin w)) {x : Fin w}
    (xm : x∈Q) (k : Nat)
    (paidScale : ∀ r∈rows,∀ u∈r.roster,k*r.tree.coreGraph.degree u≤tipCount r.tree u)
    (background tape : List (Edge w))
    (equal : tape.Perm (background++rows.flatMap PhysicalCreditRow.debit)) :
    k*(targetsInto tape W x).length≤k*(targetsInto background W x).length+
      forestLoad (rows.flatMap (fun r=>prepay r.map Q (tipCount r.tree))) x := by
  rw [(targets_into_perm equal W x).length_eq,target_into_append,List.length_append,Nat.mul_add]
  apply Nat.add_le_add_left
  clear equal
  induction rows with
  | nil => simp [targetsInto,debitTargets,forestLoad,mass]
  | cons r rs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,target_into_append,List.length_append,Nat.mul_add]
    change _≤mass (prepay r.map Q (tipCount r.tree)++rs.flatMap (fun r=>prepay r.map Q (tipCount r.tree))) _
    rw [mass_append_exact]
    apply Nat.add_le_add (scaled_head_original_row r W xm k
      (paidScale r List.mem_cons_self))
    exact ih (fun _ h=>paidScale _ (List.mem_cons_of_mem _ h))

end BHPT.SmallCore.ExceptionalSelected.DonorMeters
