module
public import BHPT.SmallCoreExternalTable
public import BHPT.SmallCoreGalvinPay

@[expose] public section
namespace BHPT.SmallCore.Regular
open SafePairs BlockEligibility SampleFactorial.Tickets

/-- A request is (external-head index, local tail). Any subset of the
available rectangular panel may be used. A donor's own block may occur
in the head panel, but is never requested. -/
structure Panel {F : Family b} {δ : Rat} (B : SettledBlock F δ) (v : Nat) where
  loc : Edge.Embedding b v
  heads : List (Fin v)
  unique : heads.Nodup
  room : heads.length≤reserveSize (exactMean F)
  requests : List (Fin heads.length × Fin b)
  once : requests.Nodup
  outside : ∀ r∈requests,∀ i,heads.get r.1≠loc.toFun i

namespace Panel
variable {F : Family b} {δ : Rat} {B : SettledBlock F δ} (A : Panel B v)

abbrev Index := Fin A.requests.length
def index (e : A.Index) := A.requests.get e
def target (e : A.Index) : Fin v := A.heads.get (A.index e).1
def origin (e : A.Index) : Fin v := A.loc.toFun (A.index e).2
noncomputable def idAt (e : A.Index) : Table.ID B :=
  Table.ticket B (Fin.castLE A.room (A.index e).1) (A.index e).2

theorem target_free (e : A.Index) (x : Fin b) : A.target e≠A.loc.toFun x :=
  A.outside _ (List.get_mem _ _) x

theorem tail_at (e : A.Index) :
    (MultiLeaf.copies B.core.frames).right (A.idAt e)=(A.index e).2 :=
  (Table.placed B _ _).2

theorem unspent (e : A.Index) : A.idAt e∉B.paid.map Prod.fst := Table.fresh B _ _

theorem index_unique {e f : A.Index} (same : A.index e=A.index f) : e=f :=
  Fin.ext (A.once.eq_of_getElem_eq e.isLt f.isLt same)

theorem distinct {e f : A.Index} (same : A.idAt e=A.idAt f) : e=f := by
  obtain ⟨h,t⟩ := Table.distinct B same
  have val := congrArg Fin.val h
  exact A.index_unique (Prod.ext (Fin.ext val) t)

theorem same_head {e f : A.Index} (same : A.target e=A.target f) :
    (A.index e).1=(A.index f).1 :=
  Fin.ext (A.unique.eq_of_getElem_eq (A.index e).1.isLt (A.index f).1.isLt same)

theorem guest_unique {e f : A.Index}
    (g : (MultiLeaf.copies B.core.frames).left (A.idAt e)=
      (MultiLeaf.copies B.core.frames).left (A.idAt f)) (h : A.target e=A.target f) : e=f := by
  have m := A.same_head h
  unfold idAt at g
  rw [m] at g
  exact A.index_unique (Prod.ext m (Table.guest_once B g))

noncomputable def graph : BipartiteCopies b v A.requests.length :=
  ⟨fun e => (MultiLeaf.copies B.core.frames).left (A.idAt e),A.origin⟩

noncomputable def bill : A.graph.LeafBill (Edge.graphComplete v) (fun _ => A.heads) where
  head := A.target
  legal _ := List.get_mem _ _
  adjacent e := Graph.adj_complete.mpr (Ne.symm (A.target_free e _))
  new_guest_label _ _ eq same := A.guest_unique eq same
  new_tail_edge _ _ eq same :=
    A.index_unique (Prod.ext (A.same_head same) (A.loc.injective eq))
  no_reverse _ f eq _ := A.target_free f _ eq.symm

theorem paid_edge (e : A.Index) :
    (A.bill.physical e).val=Orientation.name (A.loc.toFun
      ((MultiLeaf.copies B.core.frames).right (A.idAt e)),A.target e) := by
  rw [A.tail_at,BipartiteCopies.LeafBill.physical,Leaf.name_ofDistinct]
  rfl

theorem physical_once : A.bill.spent.Nodup := A.bill.spent_nodup

theorem payment_ids :
    (B.paid.map Prod.fst++(List.finRange A.requests.length).map A.idAt).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨B.unique,List.Pairwise.map _ (fun _ _ ne eq => ne (A.distinct eq))
    (List.nodup_finRange _),?_⟩
  intro x hx y hy same
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
  exact A.unspent e (same ▸ hx)

/-- Every untouched layer still exists with its original guest and
tail incidence. No partial head deletes additional IDs. -/
theorem intact (j : Fin (reserveSize (exactMean F))) (later : A.heads.length≤j.val)
    (x : Fin b) : Table.ticket B j x∉
      B.paid.map Prod.fst++(List.finRange A.requests.length).map A.idAt := by
  intro used
  rcases List.mem_append.mp used with old|new
  · exact Table.fresh B j x old
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp new
    have val := congrArg Fin.val (Table.distinct B eq).1
    have bad : (A.index e).1.val=j.val := val
    have good := (A.index e).1.isLt
    omega

end Panel
end BHPT.SmallCore.Regular
