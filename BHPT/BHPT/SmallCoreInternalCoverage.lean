module
public import BHPT.SmallCoreInternalSerial

@[expose] public section

/-! The serial ticket bill covers exactly the actual internal
residual graph. Both guest/head labels and physical edges are
globally injective, and the reserved sample copies remain untouched. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs
variable {m b p : Nat} {G : BipartiteCopies m b p} {P : TicketRows G}
variable {H : Graph b}

noncomputable def incoming (H : Graph b) (head : Fin b) : List (Fin b) := by
  classical
  exact (List.finRange b).filter (fun tail => decide (H.Adj tail head ∧ toward tail head))

theorem incoming_iff (H : Graph b) (head tail : Fin b) :
    tail∈incoming H head ↔ H.Adj tail head ∧ toward tail head := by
  classical
  simp [incoming,List.mem_finRange]

theorem incoming_nodup (H : Graph b) (head : Fin b) : (incoming H head).Nodup :=
  (List.nodup_finRange _).filter _

namespace TicketRows.Serial
variable {tails : Fin b→List (Fin b)} {Y : List (Fin b)} {spent : List (Fin p)}
  {paid : List (Fin p × Fin b)}

/-- Both head-based collision invariants are consequences of the
same tape decomposition into distinct physical heads. -/
theorem key_unique (D : P.Serial tails Y spent paid) (nd : Y.Nodup)
    (key : Fin p→α)
    (atHead : ∀ {y U} (E : P.HeadPay y U (tails y)) {x x'},
      key (E.take x)=key (E.take x')→x=x')
    {a c : Fin p × Fin b} (ha : a∈paid) (hc : c∈paid)
    (head : a.2=c.2) (ident : key a.1=key c.1) : a=c := by
  induction D with
  | done => contradiction
  | step y Y spent row later rest ih =>
    have nod := List.nodup_cons.mp nd
    rcases List.mem_append.mp ha with ea | la <;> rcases List.mem_append.mp hc with ec | lc
    · obtain ⟨copy,rc,rfl⟩ := List.mem_map.mp ea
      obtain ⟨copy',rc',rfl⟩ := List.mem_map.mp ec
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp rc
      obtain ⟨x',mx',rfl⟩ := List.mem_map.mp rc'
      have q := atHead row ident
      subst x'
      rfl
    · obtain ⟨copy,rc,rfl⟩ := List.mem_map.mp ea
      have h : y=c.2 := head
      exact False.elim (nod.1 (by rw [h]; exact (rest.all_fresh c lc).2.2.1))
    · obtain ⟨copy,rc,rfl⟩ := List.mem_map.mp ec
      have h : y=a.2 := head.symm
      exact False.elim (nod.1 (by rw [h]; exact (rest.all_fresh a la).2.2.1))
    · exact ih nod.2 la lc

theorem guest_head_unique (D : P.Serial tails Y spent paid) (nd : Y.Nodup)
    {a c : Fin p × Fin b} (ha : a∈paid) (hc : c∈paid)
    (head : a.2=c.2) (sameGuest : G.left a.1=G.left c.1) : a=c :=
  D.key_unique nd G.left (fun {y U} (E : P.HeadPay y U (tails y)) {_ _} e => E.guest_distinct e) ha hc head sameGuest

theorem arc_unique (D : P.Serial tails Y spent paid) (nd : Y.Nodup)
    {a c : Fin p × Fin b} (ha : a∈paid) (hc : c∈paid)
    (head : a.2=c.2) (sameTail : G.right a.1=G.right c.1) : a=c :=
  D.key_unique nd G.right (fun {y U} (E : P.HeadPay y U (tails y)) {x x'} e =>
    Subtype.ext ((E.tail x).symm.trans (e.trans (E.tail x')))) ha hc head sameTail

end TicketRows.Serial

namespace TicketRows
variable {spent : List (Fin p)} {paid : List (Fin p × Fin b)}

def native_edge (H : Graph b) (D : P.Serial (incoming H) (List.finRange b) spent paid)
    (packet : {a // a∈paid}) : Edge b :=
  Edge.ofDistinct (G.right packet.val.1) packet.val.2
    (H.adj_ne ((incoming_iff H _ _).mp (D.all_fresh _ packet.property).2.2.2.1).1)

theorem native_edge_mem (H : Graph b) (D : P.Serial (incoming H) (List.finRange b) spent paid)
    (packet : {a // a∈paid}) : native_edge H D packet∈H.edges := by
  have h := ((incoming_iff H _ _).mp (D.all_fresh _ packet.property).2.2.2.1).1
  exact Graph.mem_edge_of_adj (H.adj_ne h) h

theorem native_edge_inj (H : Graph b) (D : P.Serial (incoming H) (List.finRange b) spent paid)
    {a c : {a // a∈paid}} (same : native_edge H D a=native_edge H D c) : a=c := by
  have names := congrArg Subtype.val same
  unfold native_edge at names
  rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct] at names
  rcases Leaf.sorted_name_inj names with ⟨tails,heads⟩ | ⟨f,g⟩
  · exact Subtype.ext (D.arc_unique (List.nodup_finRange _) a.property c.property heads tails)
  · have first := ((incoming_iff H _ _).mp (D.all_fresh _ a.property).2.2.2.1).2
    have second := ((incoming_iff H _ _).mp (D.all_fresh _ c.property).2.2.2.1).2
    rw [f] at first
    rw [←g] at second
    exact False.elim (toward_oneway first second)

private theorem ordered_name (e : Edge b) : Orientation.name (e.low,e.high)=e.val := by
  obtain ⟨⟨x,y⟩,h⟩ := e
  change (if x.val≤y.val then (x,y) else (y,x))=(x,y)
  rw [ite_eq_left (Nat.le_of_lt h)]

theorem native_edge_cover (H : Graph b) (D : P.Serial (incoming H) (List.finRange b) spent paid)
    (e : Edge b) (edge : e∈H.edges) : ∃ a : {a // a∈paid},native_edge H D a=e := by
  have forward : H.Adj e.low e.high := ⟨e,edge,.inl ⟨rfl,rfl⟩⟩
  have backward := H.adj_symm forward
  rcases toward_total e.low_ne_high with h | h
  · have i := (incoming_iff H e.high e.low).mpr ⟨forward,h⟩
    obtain ⟨a,ha,tail⟩ := D.exact_arc_cover e.high (List.mem_finRange _) e.low i
    refine ⟨⟨(a,e.high),ha⟩,?_⟩
    apply Subtype.ext
    unfold native_edge
    rw [Leaf.name_ofDistinct]
    change Orientation.name (G.right a,e.high)=e.val
    rw [tail]
    exact ordered_name e
  · have i := (incoming_iff H e.low e.high).mpr ⟨backward,h⟩
    obtain ⟨a,ha,tail⟩ := D.exact_arc_cover e.low (List.mem_finRange _) e.high i
    refine ⟨⟨(a,e.low),ha⟩,?_⟩
    apply Subtype.ext
    unfold native_edge
    rw [Leaf.name_ofDistinct]
    change Orientation.name (G.right a,e.low)=e.val
    rw [tail]
    calc
      _=Orientation.name (e.low,e.high) := Orientation.name_swap (e.low,e.high)
      _=_ := ordered_name e

def native_edges (H : Graph b) (D : P.Serial (incoming H) (List.finRange b) spent paid) : List (Edge b) :=
  paid.attach.map (native_edge H D)

theorem native_edges_exact (H : Graph b) (D : P.Serial (incoming H) (List.finRange b) spent paid) :
    (native_edges H D).Perm H.edges := by
  have project : paid.Nodup := List.Pairwise.of_map Prod.fst (fun _ _ ne e => ne (congrArg Prod.fst e))
    (D.exact_copy_unique (fun y _ => incoming_nodup H y))
  have att : (paid.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have okay := List.Pairwise.of_map Subtype.val (fun _ _ ne e => ne (congrArg Subtype.val e)) att
  have nd : (native_edges H D).Nodup :=
    List.pairwise_map.mpr (okay.imp (fun ne e => ne (native_edge_inj H D e)))
  apply (List.perm_ext_iff_of_nodup nd H.nodup).mpr
  intro e
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact native_edge_mem H D a
  · intro h
    obtain ⟨a,ha⟩ := native_edge_cover H D e h
    exact List.mem_map.mpr ⟨a,List.mem_attach _ _,ha⟩

end TicketRows
end BHPT.SmallCore.BlockEligibility.Internal
