module
public import BHPT.SmallCoreTerminalPaperScale
public import BHPT.LeafResidualCount

@[expose] public section

/-! Count unpaid original leaf IDs before any payment, without
requiring distinct parents or assuming a terminal coloring exists. -/
namespace BHPT.SmallCore.MultiLeaf
variable {F : Family g} {H : Graph v} (P : Frames F H)

def edgeTicket (a : {a : Site F // a∈tape P}) : Leaf.Occurrence F :=
  ⟨a.1.1,Edge.ofDistinct a.1.2 ((P a.1.1).parent a.1.2)
    ((F a.1.1).graph.adj_ne ((P a.1.1).parentEdge _ ((on_tape P).mp a.2)))⟩

theorem edge_ticket_exact (a : {a : Site F // a∈tape P}) :
    edgeTicket P a∈newOcc P := by
  have pending := (on_tape P).mp a.2
  have parent := (P a.1.1).parentEdge _ pending
  have old := (F a.1.1).graph.mem_edge_of_adj ((F a.1.1).graph.adj_ne parent) parent
  have miss : a.1.2∉(P a.1.1).live := fun live => (P a.1.1).separate _ live pending
  unfold newOcc
  apply List.mem_filter.mpr
  refine ⟨Leaf.occurs_iff.mpr old,?_⟩
  cases h : retained P (edgeTicket P a)
  · rfl
  · have w := (retained_spec P).mp h
    have q : (edgeTicket P a).2.low=a.1.2 ∨ (edgeTicket P a).2.high=a.1.2 := by
      unfold edgeTicket Edge.ofDistinct
      by_cases low : a.1.2.val<((P a.1.1).parent a.1.2).val
      · rw [dite_eq_left low]
        exact .inl rfl
      · rw [dite_eq_right low]
        exact .inr rfl
    exact False.elim (q.elim (fun g => miss (g ▸ w.1)) (fun g => miss (g ▸ w.2)))

theorem edge_ticket_injective {a b : {a : Site F // a∈tape P}}
    (eq : edgeTicket P a=edgeTicket P b) : a=b := by
  obtain ⟨⟨i,x⟩,xm⟩ := a
  obtain ⟨⟨j,y⟩,ym⟩ := b
  have same : i=j := congrArg Sigma.fst eq
  subst j
  have eq2 := eq_of_heq (Sigma.mk.inj eq).2
  have name := congrArg Subtype.val eq2
  change (Edge.ofDistinct x ((P i).parent x) _).val=(Edge.ofDistinct y ((P i).parent y) _).val at name
  rw [Leaf.name_ofDistinct,Leaf.name_ofDistinct] at name
  rcases Leaf.sorted_name_inj name with h|h
  · cases h.1
    rfl
  · exact False.elim ((P i).separate y (h.2 ▸ (P i).parentLive _ ((on_tape P).mp xm)) ((on_tape P).mp ym))

theorem edge_ticket_surjective {o : Leaf.Occurrence F} (m : o∈newOcc P) :
    ∃ a : {a : Site F // a∈tape P},edgeTicket P a=o := by
  obtain ⟨i,e⟩ := o
  have h := from_newOcc P m
  have edge : (F i).graph.Adj e.low e.high := ⟨e,Leaf.occurs_iff.mp h.1,.inl ⟨rfl,rfl⟩⟩
  have names : Orientation.name (e.low,e.high)=e.val := by
    unfold Orientation.name
    have le : e.low.val≤e.high.val := Nat.le_of_lt e.property
    rw [ite_eq_left le]
    rfl
  by_cases a : e.low∈(P i).live
  · have no : e.high∉(P i).live := fun b => h.2 ((retained_spec P).mpr ⟨a,b⟩)
    have tip := ((P i).cover e.high).resolve_left no
    have ht := (P i).onlyParent _ tip _ ((F i).graph.adj_symm edge)
    refine ⟨⟨⟨i,e.high⟩,(on_tape P).mpr tip⟩,congrArg (Sigma.mk i) (Subtype.ext ?_)⟩
    change (Edge.ofDistinct e.high ((P i).parent e.high) _).val=e.val
    rw [Leaf.name_ofDistinct,←ht]
    exact (Orientation.name_swap (e.low,e.high)).trans names
  · have tip := ((P i).cover e.low).resolve_left a
    have ht := (P i).onlyParent _ tip _ edge
    refine ⟨⟨⟨i,e.low⟩,(on_tape P).mpr tip⟩,congrArg (Sigma.mk i) (Subtype.ext ?_)⟩
    change (Edge.ofDistinct e.low ((P i).parent e.low) _).val=e.val
    rw [Leaf.name_ofDistinct,←ht,names]

theorem old_and_tape_total : (oldNames P).length+(tape P).length=totalEdges F := by
  have nd : ((tape P).attach.map (edgeTicket P)).Nodup := by
    apply List.pairwise_map.mpr
    have q : (((tape P).attach).map Subtype.val).Nodup := (List.attach_map_subtype_val _).symm ▸ tape_nodup P
    exact (List.pairwise_map.mp q).imp (fun ne e => ne (congrArg Subtype.val (edge_ticket_injective P e)))
  have perm : ((tape P).attach.map (edgeTicket P)).Perm (newOcc P) :=
    (List.perm_ext_iff_of_nodup nd ((Leaf.occurrences_unique _).filter _)).mpr (by
      intro o
      constructor
      · intro h
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact edge_ticket_exact P a
      · intro h
        obtain ⟨a,ha⟩ := edge_ticket_surjective P h
        exact List.mem_map.mpr ⟨a,List.mem_attach _ _,ha⟩)
  have len := perm.length_eq
  rw [List.length_map,List.length_attach] at len
  have split := (List.filter_append_perm (retained P) (Leaf.occurrences F)).length_eq
  rw [List.length_append,Leaf.occurrences_length] at split
  unfold oldNames
  rw [List.length_map,len]
  exact split

end BHPT.SmallCore.MultiLeaf

namespace BHPT.SmallCore.SettledBlock
open MultiLeaf SampleFactorial.Tickets

variable {F : Family b} {δ : Rat} (B : SettledBlock F δ)

theorem original_tape_spent :
    (Edge.complete b).length+(residualIDs B.core.frames (B.paid.map Prod.fst)).length=totalEdges F := by
  have total := old_and_tape_total B.core.frames
  have h := B.partition.length_eq
  rw [List.length_append,List.length_map,List.length_map] at h
  have residual := (Hall.perm_without (List.nodup_finRange _)
    B.unique (fun _ _ => List.mem_finRange _)).length_eq
  change (B.paid.map Prod.fst++residualIDs B.core.frames (B.paid.map Prod.fst)).length=_ at residual
  rw [List.length_append,List.length_map,List.length_finRange] at residual
  change (oldNames B.core.frames).length + B.paid.length = (Edge.complete b).length at h
  omega

end BHPT.SmallCore.SettledBlock

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SampleFactorial.Tickets

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

def settledInternalNames (i : Fin Z.l) : List (Orientation.Arc (m+1+p)) :=
  (Edge.complete (width n R)).map fun e =>
    Orientation.name ((Z.regLoc i).toFun e.low,(Z.regLoc i).toFun e.high)

theorem settled_internal_eq {W : Fin Z.l→Int} (A : CycleChoice W (width n R))
    (l3 : 3≤Z.l) (used : List (Orientation.Arc (m+1+p))) (room : Z.PanelRoom) (i : Fin Z.l) :
    Z.terminalInternalNames A l3 used room i=Z.settledInternalNames i := by
  unfold terminalInternalNames settledInternalNames
  rw [List.map_map]
  rfl

theorem settled_internal_noncycle {i j : Fin Z.l} (ne : i≠j) (x y : Fin (width n R)) :
    Orientation.name ((Z.regLoc i).toFun x,(Z.regLoc j).toFun y)∉
      (List.finRange Z.l).flatMap Z.settledInternalNames := by
  intro em
  obtain ⟨k,_,km⟩ := List.mem_flatMap.mp em
  obtain ⟨e,_,eq⟩ := List.mem_map.mp km
  rcases Leaf.sorted_name_inj eq with s|s
  · exact ne ((Z.reg_addr_pairwise s.1).symm.trans (Z.reg_addr_pairwise s.2))
  · exact ne ((Z.reg_addr_pairwise s.2).symm.trans (Z.reg_addr_pairwise s.1))

theorem settled_internal_used (i : Fin Z.l) (x y : Fin (width n R)) (ne : x≠y) :
    Orientation.name ((Z.regLoc i).toFun x,(Z.regLoc i).toFun y)∈
      (List.finRange Z.l).flatMap Z.settledInternalNames := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨Edge.ofDistinct x y ne,Edge.mem_complete _,?_⟩⟩
  unfold Edge.ofDistinct
  split
  · rfl
  · exact Orientation.name_swap ((Z.regLoc i).toFun x,(Z.regLoc i).toFun y)

theorem settled_internal_real {e : Orientation.Arc (m+1+p)}
    (em : e∈(List.finRange Z.l).flatMap Z.settledInternalNames) :
    ∃ f : Edge (m+1+p),f.val=e := by
  obtain ⟨k,_,km⟩ := List.mem_flatMap.mp em
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp km
  exact ⟨Edge.ofDistinct _ _ (fun eq => a.low_ne_high ((Z.regLoc k).injective eq)),Leaf.name_ofDistinct _⟩

theorem settled_regular_mass :
    ((List.finRange Z.l).flatMap Z.settledInternalNames).length+
      Series (fun i => (residualIDs (Z.regRow i).paid.core.frames ((Z.regRow i).paid.paid.map Prod.fst)).length)=
    Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len)) := by
  rw [List.length_flatMap]
  let f (i : Fin Z.l) := (Z.settledInternalNames i).length
  let res (i : Fin Z.l) := (residualIDs (Z.regRow i).paid.core.frames ((Z.regRow i).paid.paid.map Prod.fst)).length
  have eq : ((List.finRange Z.l).map f).sum=Series f := by
    simp only [Series,List.finRange,List.map_ofFn,Function.comp_def]
  change ((List.finRange Z.l).map f).sum+Series res=_
  rw [eq,←series_add]
  apply congrArg Series
  funext i
  simpa only [f,res,settledInternalNames,List.length_map] using (Z.regRow i).paid.original_tape_spent

def physicalPriorNames (oldNonregular : List (Edge (m+1+p))) : List (Orientation.Arc (m+1+p)) :=
  oldNonregular.map Subtype.val++(List.finRange Z.l).flatMap Z.settledInternalNames

theorem prior_count_from_original_mass (oldNonregular : List (Edge (m+1+p)))
    (total : oldNonregular.length+
      Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
        (Edge.complete (m+1+p)).length) :
    (Z.physicalPriorNames oldNonregular).length+
      Series (fun i => (residualIDs (Z.regRow i).paid.core.frames ((Z.regRow i).paid.paid.map Prod.fst)).length)=
      (Edge.complete (m+1+p)).length := by
  unfold physicalPriorNames
  rw [List.length_append,List.length_map,Nat.add_assoc,Z.settled_regular_mass,total]

variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)

structure OriginalPrior (oldNonregular : List (Edge (m+1+p))) (Fcap : Nat) : Prop where
  noRepeat : (Z.physicalPriorNames oldNonregular).Nodup
  fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→Orientation.name (x,y)∈oldNonregular.map Subtype.val
  size : oldNonregular.length+
    Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
      (Edge.complete (m+1+p)).length
  safe : ∀ i j x y,i≠j→Orientation.name ((Z.regLoc i).toFun x,(Z.regLoc j).toFun y)∈oldNonregular.map Subtype.val →
    ∃ (e : Edge Z.l) (em : e∈(withoutCycle Z.l).edges),C.safe (originalIndex (withoutCycle Z.l) e em) ∧
      ((e.low=i ∧ e.high=j) ∨ (e.high=i ∧ e.low=j))
  lowCharge : ∀ i x,(Z.physicalDamage (Z.physicalPriorNames oldNonregular)).degree ((Z.regLoc i).toFun x)≤Fcap

theorem original_prior_certificate (l3 : 3≤Z.l) {oldNonregular : List (Edge (m+1+p))} {Fcap : Nat}
    (A : Z.OriginalPrior C oldNonregular Fcap) :
    Z.TerminalPhysical (Z.physicalPriorNames oldNonregular) C Fcap where
  cycleClear i x y h := by
    have adj := Z.cyc_other l3 i
    have neq := adj.2.1.symm
    rcases List.mem_append.mp h with h|h
    · obtain ⟨e,em,_,way⟩ := A.safe i (cycSucc i) x y neq h
      rcases way with a|a
      · have fail := (Z.edge_not_cycle em).2
        rw [a.1,a.2] at fail
        exact fail rfl
      · have fail := (Z.edge_not_cycle em).1
        rw [a.1,a.2,cyc_pred_succ] at fail
        exact fail rfl
    · exact Z.settled_internal_noncycle neq x y h
  fringeDone x hx y hy ne := List.mem_append_left _ (A.fringe x hx y hy ne)
  insideDone i x y ne := List.mem_append_right _ (Z.settled_internal_used i x y ne)
  priorND := A.noRepeat
  priorReal x xm := by
    rcases List.mem_append.mp xm with old|internal
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp old
      exact ⟨e,rfl⟩
    · exact Z.settled_internal_real internal
  priorInvoice := Z.prior_count_from_original_mass oldNonregular A.size
  damageDegree := A.lowCharge
  damageSafe e em hit := by
    obtain ⟨x,y,xy⟩ := hit
    let low := (Z.regLoc e.low).toFun x
    let hi := (Z.regLoc e.high).toFun y
    have ne : low≠hi := fun eq => e.low_ne_high (Z.reg_addr_pairwise eq)
    have proof := (Z.mem_physical_damage _).mp
      ((Z.physicalDamage (Z.physicalPriorNames oldNonregular)).mem_edge_of_adj ne xy)
    have key : Orientation.name (low,hi)∈Z.physicalPriorNames oldNonregular := by
      rw [←Leaf.name_ofDistinct ne]
      exact proof.2
    rcases List.mem_append.mp key with old|internal
    · obtain ⟨f,fm,fs,fw⟩ := A.safe e.low e.high x y e.low_ne_high old
      have same := equality_of_endpoints (g:=f) (h:=e) (x:=e.low) (y:=e.high)
        (fw.elim (fun q => .inl ⟨q.1.symm,q.2.symm⟩) (fun q => .inr ⟨q.1.symm,q.2.symm⟩)) (.inl ⟨rfl,rfl⟩)
      exact same ▸ fs
    · exact False.elim (Z.settled_internal_noncycle e.low_ne_high x y internal)

end BHPT.SmallCore.Regular.Layout

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)

theorem terminal_complete_of_original_prior {nu : Rat} {cap : Nat}
    (data : Z.TerminalCoarse nu cap)
    (scale : Scale n R δ) (accepted : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (cheap : 1000*β≤1)
    {oldNonregular : List (Edge (m+1+p))}
    (prior : Z.OriginalPrior C oldNonregular cap) :
    let regular i := BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len
    ∃ E : (i : Fin Z.l)→(j : Fin (width n R))→Edge.Embedding ((regular i) j).order (m+1+p),
      (∀ i j x,x∈((Z.regRow i).paid.core.frames j).live→
        (E i j).toFun x=(Z.regLoc i).toFun (((Z.regRow i).paid.core.frames j).placed.image x)) ∧
      (oldNonregular.map Subtype.val++(List.finRange Z.l).flatMap (fun i =>
        (Leaf.occurrences (regular i)).map (fun a => (Edge.map (E i a.1) a.2).val))).Perm
          ((Edge.complete (m+1+p)).map Subtype.val) := by
  let anchors := Z.physicalPriorNames oldNonregular
  have N := Z.coarse_numerics nu cap data scale accepted
  have P := Z.original_prior_certificate C (Nat.le_trans (by decide) N.l4) prior
  exact Z.terminal_complete_given_verified_prior anchors C N P scale accepted thin cheap
    (oldNonregular.map Subtype.val) (fun A l3 room => by
      have eq : Z.terminalInternalNames A l3 anchors room=Z.settledInternalNames :=
        funext (Z.settled_internal_eq A l3 anchors room)
      rw [eq]
      exact List.Perm.refl _)

end BHPT.SmallCore.Regular.Layout
