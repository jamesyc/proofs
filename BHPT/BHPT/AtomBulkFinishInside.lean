module
public import BHPT.AtomBulkFinishAccess

@[expose] public section

/-! # Interior edges, without orientation or exception shortcuts

Each true interior edge is represented by one nonroot child. The
cost of discarding a row of such edges is bounded by its site debt
even if the special vertex has arbitrarily many internal children.
-/
namespace BHPT.AtomPrep
open Nibble Decomp
variable {g v : Nat} {S : AtomTemplate v g}

def AtomTemplate.inside (S : AtomTemplate v g) :=
  S.graph.edges.filter fun t => decide (t.high.val<S.free)

namespace RootedBulk
variable (R : RootedBulk S)

def trunkEdge (x : Fin S.free) (h : x.val+1<S.free) : LocalEdge S :=
  ⟨(Fin.castAdd S.fixed x,Fin.castAdd S.fixed ⟨_,(R.order _ h).2⟩),(R.order _ h).1⟩

theorem eq_trunk (t : LocalEdge S) (x : Fin S.free)
    (h : x.val+1<S.free) (l : t.low.val=x.val) (u : t.high.val=R.parent x.val) :
    t=R.trunkEdge x h := by
  exact Subtype.ext (Prod.ext (Fin.ext l) (Fin.ext u))

theorem trunk_mem (x : Fin S.free) (h : x.val+1<S.free) :
    R.trunkEdge x h∈S.graph.edges := by
  obtain ⟨t,m,l,u⟩ := R.parentEdge _ h
  exact R.eq_trunk t x h l u ▸ m

theorem trunk_inside (x : Fin S.free) (h : x.val+1<S.free) :
    (R.trunkEdge x h).high.val<S.free := (R.order _ h).2

def parentRows (x : Fin S.free) :=
  if h : x.val+1<S.free then [R.trunkEdge x h] else []

theorem low_of_row {x : Fin S.free} {t} (m : t∈R.parentRows x) :
    t.low.val=x.val := by
  rw [parentRows] at m
  split at m
  · rw [List.mem_singleton.mp m]; rfl
  exact False.elim (List.not_mem_nil m)

theorem all_inside :
    ((List.finRange _).flatMap R.parentRows).Perm S.inside := by
  have nd : ((List.finRange _).flatMap R.parentRows).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      rw [parentRows]; split <;> simp
    apply (List.nodup_finRange _).imp
    intro x y ne t p u q eq
    subst u
    exact ne (Fin.ext ((R.low_of_row p).symm.trans (R.low_of_row q)))
  apply (List.perm_ext_iff_of_nodup nd (S.graph.nodup.filter _)).mpr
  intro t
  simp only [List.mem_filter,decide_eq_true_eq,List.mem_flatMap,
    List.mem_finRange,true_and]
  constructor
  · rintro ⟨x,h⟩
    rw [parentRows] at h
    split at h
    · rename_i r
      rw [List.mem_singleton.mp h]
      exact ⟨R.trunk_mem x r,R.trunk_inside x r⟩
    exact False.elim (List.not_mem_nil h)
  rintro ⟨m,u⟩
  have d : t.low.val<t.high.val := t.property
  let x : Fin S.free := ⟨_,Nat.lt_trans d u⟩
  have h : x.val+1<S.free := Nat.lt_of_le_of_lt d u
  exact ⟨x,by rw [parentRows,dite_eq_left h]; exact List.mem_singleton.mpr (R.eq_trunk t x h rfl (R.internal t m u))⟩

theorem inside_sum (f : LocalEdge S→Rat) :
    ((List.finRange S.free).map fun x =>
      if h : x.val+1<S.free then f (R.trunkEdge x h) else 0).sum=(S.inside.map f).sum := by
  rw [←rat_sum_perm R.all_inside f,bulk_sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [parentRows]; split <;> simp [Rat.add_zero]

theorem inside_nat (f : LocalEdge S→Nat) :
    ((List.finRange S.free).map fun x =>
      if h : x.val+1<S.free then f (R.trunkEdge x h) else 0).sum=(S.inside.map f).sum := by
  rw [←(R.all_inside.map f).sum_nat,Tariff.nested]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [parentRows]; split <;> simp

theorem exception_debit (bad : Prop) [Decidable bad] [DecidablePred R.Special] :
    (S.inside.map fun t => if bad ∨ R.Special t.low.val ∨ R.Special t.high.val then 1 else 0).sum ≤
      ((List.finRange S.free).map fun x =>
        if bad ∨ R.Special x.val then S.siteWeight x else 0).sum := by
  let mask := fun (t : LocalEdge S) (x : Fin S.free) =>
    (bad ∨ R.Special x.val) ∧ Graph.incident (Fin.castAdd S.fixed x) t=true
  letI : ∀ t,DecidablePred (mask t) := fun t x => by unfold mask;infer_instance
  have cover (t) (m : t∈S.inside) (gone : bad ∨ R.Special t.low.val ∨ R.Special t.high.val) :
      ∃ x∈List.finRange S.free,mask t x := by
    have i : t.high.val<S.free := of_decide_eq_true (List.mem_filter.mp m).2
    by_cases q : bad ∨ R.Special t.low.val
    · exact ⟨⟨_,Nat.lt_trans t.property i⟩,List.mem_finRange _,q,decide_eq_true (.inl rfl)⟩
    exact ⟨⟨_,i⟩,List.mem_finRange _,by grind,decide_eq_true (.inr rfl)⟩
  apply Nat.le_trans (Tariff.charge_union S.inside _ (fun _ => 1) _ mask cover)
  apply DegreeLedger.sum_map_le
  intro x _
  rw [Tariff.masked,DegreeLedger.sum_map_const,Nat.one_mul]
  by_cases d : bad ∨ R.Special x.val
  · rw [ite_eq_left d]
    have sub : (S.inside.filter (fun t => decide (mask t x))).Sublist
        (S.graph.edges.filter (Graph.incident (Fin.castAdd S.fixed x))) := by
      have eq : (fun t => decide (mask t x))=Graph.incident (Fin.castAdd S.fixed x) := by
        funext t
        apply Bool.eq_iff_iff.mpr
        simp only [mask,d,true_and,decide_eq_true_eq]
      rw [eq]
      exact List.Sublist.filter _ (List.filter_sublist ..)
    exact Nat.le_trans sub.length_le (Nat.le_add_left _ _)
  simp [mask,d]

end RootedBulk
end BHPT.AtomPrep
