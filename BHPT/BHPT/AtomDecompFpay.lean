module
public import BHPT.AtomDecompFreceipt

@[expose] public section

/-! Every restored original edge is paid by exactly one of the original
leaf bill and the paid reduced-tree embedding. The two lists actually
use disjoint physical edges. -/
namespace BHPT.AtomPrep.Parity
open Binary PathCase

theorem map_names {v w : Nat} (f : Edge.Embedding v w) {x y : Fin v} (ne : x≠y) :
    (Edge.map f (Edge.ofDistinct x y ne)).val=Orientation.name (f.toFun x,f.toFun y) := by
  unfold Edge.map
  rw [Leaf.name_ofDistinct]
  unfold Edge.ofDistinct
  split
  · rfl
  · exact Orientation.name_swap (f.toFun x,f.toFun y)

def Row.put {T : Tree} (t : Row T) : Edge.Embedding t.body.order T.order where
  toFun := t.get
  injective {x y} e := by
    have := congrArg t.number e
    rwa [t.number_get,t.number_get] at this

namespace Batch
open LeafRoster

variable {g n c d : Nat} {F : Family g} (W : Batch F)
  {B : (i : Fin g)→BarePacking (W.family i)} {C : Plans B}
  (A : Exterior C n) (V : W.Ports A)
  {pending : List (Fin (hostOrder n) × Fin (hostOrder n))}
  (R : BReceipt (L:=W.roster A V) (H:=A.residual) pending c d)
  (P : PaidCrops (W.after A V R))
  (stay : W.Clear (C:=C))

def old (e : Leaf.Occurrence W.family) : Leaf.Occurrence F :=
  ⟨e.1,Edge.map (W.rows e.1).put e.2⟩

def tip (s : Site (F:=F)) (m : s∈W.ids) : Leaf.Occurrence F :=
  ⟨s.1,Edge.ofDistinct s.2 ((W.rows s.1).parent s.2)
   (Graph.adj_ne ((W.rows s.1).edge _ (W.mem_ids.mp m)))⟩

def booking (b : (W.roster A V).Bill A.residual) :=
  W.tip (W.send A V b) (W.sent A V b)

theorem cases_pay {e : Leaf.Occurrence F} (h : e∈Leaf.occurrences F) :
    (∃ f∈Leaf.occurrences W.family, W.old f = e) ∨
    (∃ b∈R.bills,W.booking A V b=e) := by
  rcases e with ⟨i,x⟩
  have rel : (F i).graph.Adj x.low x.high :=
    ⟨x,Leaf.occurs_iff.mp h,.inl ⟨rfl,rfl⟩⟩
  have lt : x.low.val<x.high.val := x.property
  have use : ∀ s (m : s∈W.ids),W.tip s m=⟨i,x⟩→∃ b∈R.bills,W.booking A V b=⟨i,x⟩ := by
    intro s m eq
    obtain ⟨b,hb,rfl⟩ := W.billed A V R m
    exact ⟨b,hb,eq⟩
  by_cases a : x.low∈(W.rows i).gone
  · right
    apply use ⟨i,x.low⟩ (W.mem_ids.mpr a)
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    rw [Leaf.name_ofDistinct,←(W.rows i).only x.low a x.high rel]
    exact ite_eq_left (Nat.le_of_lt lt)
  by_cases b : x.high∈(W.rows i).gone
  · right
    apply use ⟨i,x.high⟩ (W.mem_ids.mpr b)
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    rw [Leaf.name_ofDistinct,←(W.rows i).only x.high b x.low ((F i).graph.adj_symm rel)]
    exact ite_eq_right (Nat.not_le_of_lt lt)
  left
  have rr : (W.family i).graph.Adj ((W.rows i).number x.low) ((W.rows i).number x.high) := by
    rw [(W.rows i).adj,(W.rows i).get_number x.low a,(W.rows i).get_number x.high b]
    exact rel
  refine ⟨⟨i,Edge.ofDistinct _ _ (Graph.adj_ne rr)⟩,
    Leaf.occurs_iff.mpr ((W.family i).graph.mem_edge_of_adj (Graph.adj_ne rr) rr),?_⟩
  apply congrArg (Sigma.mk i)
  apply Subtype.ext
  rw [map_names]
  unfold Row.put
  dsimp
  rw [(W.rows i).get_number x.low a,(W.rows i).get_number x.high b]
  exact ite_eq_left (Nat.le_of_lt lt)

noncomputable def charge (e : Leaf.Occurrence F) :=
  Edge.map (W.placement A V R P stay e.1) e.2

theorem old_charge (e) :
    W.charge A V R P stay (W.old e) = Edge.map (P.embedding e.1) e.2 := by
  apply Subtype.ext
  let i := e.1
  change (Edge.map (W.placement A V R P stay i)
    (Edge.ofDistinct ((W.rows i).get e.2.low) ((W.rows i).get e.2.high)
        (fun h => e.2.low_ne_high ((W.rows i).put.injective h)))).val =
    (Edge.ofDistinct (P.place i e.2.low) (P.place i e.2.high) (fun h => e.2.low_ne_high (P.place_inj i h))).val
  rw [map_names,Leaf.name_ofDistinct]
  change Orientation.name
    (W.value A V R P ⟨i,(W.rows i).get e.2.low⟩,
     W.value A V R P ⟨i,(W.rows i).get e.2.high⟩) = _
  rw [W.rest_value A V R P _ _ ((W.rows i).fresh _),
      W.rest_value A V R P _ _ ((W.rows i).fresh _),
      (W.rows i).number_get,(W.rows i).number_get]

theorem booked_charge {b} (hb : b∈R.bills) :
    W.charge A V R P stay (W.booking A V b)=b.edge := by
  let s := W.send A V b
  have mem : s.2∈(W.rows s.1).gone := W.mem_ids.mp (W.sent A V b)
  have e := (W.rows s.1).edge _ mem
  have fresh := (W.rows s.1).live _ mem
  have live := stay s.1 (List.ne_nil_of_mem mem) (W.parent s)
  apply Subtype.ext
  change (Edge.map (W.placement A V R P stay s.1)
    (Edge.ofDistinct s.2 ((W.rows s.1).parent s.2) (Graph.adj_ne e))).val=
     (Edge.ofDistinct _ _ (Graph.adj_ne b.adj)).val
  rw [map_names,Leaf.name_ofDistinct]
  change Orientation.name (W.value A V R P s,W.value A V R P ⟨s.1,(W.rows s.1).parent s.2⟩)=
    Orientation.name (A.image s.1 (W.parent s),b.head)
  rw [show W.value A V R P s=b.head from W.billed_value A V R P hb,
      W.rest_value A V R P _ _ fresh]
  change Orientation.name (b.head,P.place s.1 (W.parent s))=_
  rw [P.place_old live]
  exact Orientation.name_swap (A.image s.1 (W.parent s),b.head)

theorem charge_injective {e f} (me : e∈Leaf.occurrences F) (mf : f∈Leaf.occurrences F)
    (eq : W.charge A V R P stay e=W.charge A V R P stay f) : e=f := by
  rcases W.cases_pay A V R me with ⟨a,m,rfl⟩|⟨b,h,rfl⟩ <;>
    rcases W.cases_pay A V R mf with ⟨a',m',rfl⟩|⟨b',h',rfl⟩
  · rw [W.old_charge,W.old_charge] at eq
    exact congrArg W.old (PathPayment.lifted P m m' eq)
  · rw [W.old_charge,W.booked_charge A V R P stay h'] at eq
    exact False.elim (W.disjoint A V R P m h' eq)
  · rw [W.old_charge,W.booked_charge A V R P stay h] at eq
    exact False.elim (W.disjoint A V R P m' h eq.symm)
  · rw [W.booked_charge A V R P stay h,W.booked_charge A V R P stay h'] at eq
    exact congrArg (W.booking A V) (eq_of_nodup_key _ _ R.paid.edges h h' eq)

/-- This returns a placement on the unpruned family itself. -/
noncomputable def finish : Packing n F where
  embeddings := W.placement A V R P stay
  disjoint := by
    rw [←Leaf.map_occurrences]
    exact nodup_key_of_injective_on _ (W.charge A V R P stay)
      (Leaf.occurrences_unique F) (W.charge_injective A V R P stay)

end Batch
end BHPT.AtomPrep.Parity
