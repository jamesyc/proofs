module
public import BHPT.SmallCoreNativeMixedRejoin
public import BHPT.SmallCoreTerminalBatches

@[expose] public section

/-! Native first and second stage addresses on every regular block.
The second-side duty uses the complement of the *actual* first
payments, which is what prevents a reverse payment across blocks. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native BipartiteCopies.Prescribed ComplementaryFlow SampleFactorial.Tickets

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
variable (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom)

noncomputable abbrev suffixPanel (i : Fin Z.l) := Z.cyclePanel A l3 used i (room i)
noncomputable abbrev suffixDemand (i : Fin Z.l) :=
  residualGraph (Z.regRow i).paid.core.frames (Z.suffixPanel A l3 used room i).ledger

def pays (head : ∀ i,Fin (Z.suffixPanel A l3 used room i).remainder.length→Fin Z.l×Fin (width n R))
    (i j : Fin Z.l) (x y : Fin (width n R)) : Prop :=
  ∃ e,(Z.suffixDemand A l3 used room i).right e=x ∧ head i e=(j,y)

structure TerminalCross where
  head : ∀ i,Fin (Z.suffixPanel A l3 used room i).remainder.length→Fin Z.l×Fin (width n R)
  first : Fin Z.l→Fin Z.l→Prop
  direction : ∀ i j,i≠j→j≠cycPred i→j≠cycSucc i→first i j ∨ first j i
  existsEdge : ∀ i e,
    Z.pairAvailable (Z.physicalNoncycle used) i (head i e).1 ((Z.suffixDemand A l3 used room i).right e) (head i e).2
  sameGuest : ∀ i e f,(Z.suffixDemand A l3 used room i).left e=(Z.suffixDemand A l3 used room i).left f→
    head i e=head i f→e=f
  sameTail : ∀ i e f,(Z.suffixDemand A l3 used room i).right e=(Z.suffixDemand A l3 used room i).right f→
    head i e=head i f→e=f
  secondDuty : ∀ i j,first i j→∀ x y,Z.pays A l3 used room head j i y x↔
    Z.pairAvailable (Z.physicalNoncycle used) i j x y ∧ ¬Z.pays A l3 used room head i j x y

namespace TerminalCross
variable {Z A l3 used room} (Q : Z.TerminalCross A l3 used room)

noncomputable abbrev Leaf (_ : Z.TerminalCross A l3 used room) (i : Fin Z.l) := Fin (Z.suffixPanel A l3 used room i).remainder.length

noncomputable def tail (i : Fin Z.l) (e : Q.Leaf i) : Fin (width n R) :=
  (Z.suffixDemand A l3 used room i).right e

noncomputable def homeTail (i : Fin Z.l) (e : Q.Leaf i) : Fin (m+1+p) :=
  (Z.regLoc i).toFun (Q.tail i e)

def homeHead (i : Fin Z.l) (e : Q.Leaf i) : Fin (m+1+p) :=
  (Z.regLoc (Q.head i e).1).toFun (Q.head i e).2

noncomputable def named (i : Fin Z.l) (e : Q.Leaf i) : Orientation.Arc (m+1+p) :=
  Orientation.name (Q.homeTail i e,Q.homeHead i e)

theorem direction_for_adj {i j : Fin Z.l} {x y : Fin (width n R)}
    (h : Z.pairAvailable (Z.physicalNoncycle used) i j x y) :
    i≠j ∧ j≠cycPred i ∧ j≠cycSucc i := by
  obtain ⟨a,am,t|t⟩ := h
  all_goals have fact := (Z.mem_physical_noncycle.mp am).1
  · have v : Z.noncycleRegular ((Z.regLoc i).toFun x) ((Z.regLoc j).toFun y) := t.1.symm ▸ t.2.symm ▸ fact
    obtain ⟨u,w,c,d,hx,hy,key⟩ := v
    exact (Z.reg_addr_pairwise hx) ▸ (Z.reg_addr_pairwise hy) ▸ key
  · have v : Z.noncycleRegular ((Z.regLoc j).toFun y) ((Z.regLoc i).toFun x) := t.1.symm ▸ t.2.symm ▸ fact
    obtain ⟨u,w,c,d,hx,hy,key⟩ := Z.noncycle_swap v
    exact (Z.reg_addr_pairwise hx) ▸ (Z.reg_addr_pairwise hy) ▸ key

theorem terminal_off_panel (i : Fin Z.l) (e : Q.Leaf i) :
    Q.homeHead i e∉(Z.suffixPanel A l3 used room i).heads := by
  let j := (Q.head i e).1
  have good := direction_for_adj (Q.existsEdge i e)
  intro hit
  change Q.homeHead i e∈Z.fringeLabels++(Z.regHosts (cycSucc i)++Z.regHosts (cycPred i)) at hit
  rcases List.mem_append.mp hit with h|h
  · exact Z.reg_addr_fringe j (Q.head i e).2 h
  · rcases List.mem_append.mp h with next|prev
    · obtain ⟨z,eq⟩ := Z.mem_reg_hosts.mp next
      exact good.2.2 (Z.reg_addr_pairwise eq).symm
    · obtain ⟨z,eq⟩ := Z.mem_reg_hosts.mp prev
      exact good.2.1 (Z.reg_addr_pairwise eq).symm

theorem terminal_off_home (i : Fin Z.l) (e : Q.Leaf i) :
    ¬(Z.suffixPanel A l3 used room i).inHome (Q.homeHead i e) := by
  rintro ⟨x,h⟩
  exact (direction_for_adj (Q.existsEdge i e)).1 (Z.reg_addr_pairwise h)

theorem same_head_addr {i j : Fin Z.l} {e : Q.Leaf i} {f : Q.Leaf j}
    (eq : Q.homeHead i e=Q.homeHead j f) : Q.head i e=Q.head j f := by
  change (Z.regLoc (Q.head i e).1).toFun (Q.head i e).2 =
    (Z.regLoc (Q.head j f).1).toFun (Q.head j f).2 at eq
  have t := Z.reg_addr_pairwise eq
  rw [←t] at eq
  exact Prod.ext t ((Z.regLoc _).injective eq)

theorem noReverse {i j : Fin Z.l} {e : Q.Leaf i} {f : Q.Leaf j}
    (out : Q.homeTail i e=Q.homeHead j f) (back : Q.homeHead i e=Q.homeTail j f) : False := by
  let x := Q.tail i e
  let y := Q.tail j f
  have jEq : (Q.head i e).1=j := Z.reg_addr_pairwise back
  have iEq : (Q.head j f).1=i := Z.reg_addr_pairwise out.symm
  change (Z.regLoc (Q.head i e).1).toFun (Q.head i e).2=(Z.regLoc j).toFun y at back
  change (Z.regLoc i).toFun x=(Z.regLoc (Q.head j f).1).toFun (Q.head j f).2 at out
  rw [jEq] at back
  rw [iEq] at out
  have h : Q.head i e=(j,y) := Prod.ext jEq ((Z.regLoc _).injective back)
  have k : Q.head j f=(i,x) := Prod.ext iEq ((Z.regLoc _).injective out.symm)
  have xy : Z.pairAvailable (Z.physicalNoncycle used) i j x y := by
    have paid := Q.existsEdge i e
    rw [h] at paid
    exact paid
  have ip : Z.pays A l3 used room Q.head i j x y := ⟨e,rfl,h⟩
  have jp : Z.pays A l3 used room Q.head j i y x := ⟨f,rfl,k⟩
  have race := direction_for_adj xy
  rcases Q.direction i j race.1 race.2.1 race.2.2 with ij|ji
  · exact ((Q.secondDuty i j ij x y).mp jp).2 ip
  · exact ((Q.secondDuty j i ji y x).mp ip).2 jp

theorem all_named_inj {i j : Fin Z.l} {e : Q.Leaf i} {f : Q.Leaf j}
    (same : Q.named i e=Q.named j f) :
    (⟨i,e⟩ : (k : Fin Z.l)×Q.Leaf k)=⟨j,f⟩ := by
  rcases Leaf.sorted_name_inj same with straight|reverse
  · have ij := Z.reg_addr_pairwise straight.1
    subst j
    have eq := Q.sameTail i e f ((Z.regLoc i).injective straight.1) (Q.same_head_addr straight.2)
    cases eq
    rfl
  · exact False.elim (Q.noReverse reverse.1 reverse.2)

noncomputable def headTable (i : Fin Z.l) : (Z.suffixPanel A l3 used room i).TerminalHeads :=
  ⟨Q.homeHead i,Q.terminal_off_home i,Q.terminal_off_panel i,
    fun e f h eq => Q.sameGuest i e f h (Q.same_head_addr eq),
    fun _ _ h => eq_of_heq (Sigma.mk.inj (Q.all_named_inj (i:=i) (j:=i) h)).2⟩

theorem pays_every_pair {i j : Fin Z.l} {x y : Fin (width n R)}
    (available : Z.pairAvailable (Z.physicalNoncycle used) i j x y) :
    Z.pays A l3 used room Q.head i j x y ∨ Z.pays A l3 used room Q.head j i y x := by
  classical
  have geometry := direction_for_adj available
  rcases Q.direction i j geometry.1 geometry.2.1 geometry.2.2 with ij|ji
  · by_cases first : Z.pays A l3 used room Q.head i j x y
    · exact .inl first
    · exact .inr ((Q.secondDuty i j ij x y).mpr ⟨available,first⟩)
  · by_cases first : Z.pays A l3 used room Q.head j i y x
    · exact .inr first
    · exact .inl ((Q.secondDuty j i ji y x).mpr ⟨(Z.physicalNoncycle used).adj_symm available,first⟩)

noncomputable def names : List (Orientation.Arc (m+1+p)) :=
  (List.finRange Z.l).flatMap (fun i => (List.finRange (Z.suffixPanel A l3 used room i).remainder.length).map
    (Q.named i))

theorem names_nd : Q.names.Nodup := by
  unfold names
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => List.Pairwise.map _ (fun e f ne eq => ne
    (eq_of_heq (Sigma.mk.inj (Q.all_named_inj (i:=i) (j:=i) eq)).2)) (List.nodup_finRange _),?_⟩
  apply (List.nodup_finRange _).imp
  intro i j ne x hx y hy eq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact ne (congrArg Sigma.fst (Q.all_named_inj (i:=i) (j:=j) eq))

theorem names_exact : Q.names.Perm ((Z.physicalNoncycle used).edges.map Subtype.val) := by
  have nd : ((Z.physicalNoncycle used).edges.map Subtype.val).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Subtype.ext eq)) (Z.physicalNoncycle used).nodup
  apply (List.perm_ext_iff_of_nodup Q.names_nd nd).mpr
  intro e
  constructor
  · intro em
    obtain ⟨i,_,r⟩ := List.mem_flatMap.mp em
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
    let H := Z.physicalNoncycle used
    have on : H.Adj (Q.homeTail i j) (Q.homeHead i j) := Q.existsEdge i j
    refine List.mem_map.mpr ⟨Edge.ofDistinct _ _ (H.adj_ne on),H.mem_edge_of_adj _ on,?_⟩
    exact Leaf.name_ofDistinct _
  · intro hm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp hm
    obtain ⟨i,j,x,y,xx,yy,geom⟩ := (Z.mem_physical_noncycle.mp em).1
    have avail : Z.pairAvailable (Z.physicalNoncycle used) i j x y :=
      ⟨e,em,.inl ⟨xx,yy⟩⟩
    have en : Orientation.name (Edge.low e,Edge.high e)=e.val := by
      have le : (Edge.low e).val≤(Edge.high e).val := Nat.le_of_lt e.property
      rw [Orientation.name,ite_eq_left le]
      rfl
    rcases Q.pays_every_pair avail with ⟨f,fx,fy⟩|⟨f,fx,fy⟩
    · refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨f,List.mem_finRange _,?_⟩⟩
      change (Z.suffixDemand A l3 used room _).right f = _ at fx
      unfold named homeTail homeHead tail
      rw [fx,fy,xx,yy,en]
    · refine List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨f,List.mem_finRange _,?_⟩⟩
      change (Z.suffixDemand A l3 used room _).right f = _ at fx
      unfold named homeTail homeHead tail
      rw [fx,fy,xx,yy,←en]
      exact Orientation.name_swap (Edge.low e,Edge.high e)

end TerminalCross
end BHPT.SmallCore.Regular.Layout
