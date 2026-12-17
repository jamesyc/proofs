module
public import BHPT.SmallCoreTerminalPriorInvoice
public import BHPT.SmallCoreOrdinarySetup
public import BHPT.SmallCoreOrdinaryWholePhase

@[expose] public section

/-! Join the counted ordinary replay to the late terminal stock.
Only earlier giant/forest payments and the real ordinary replay may
damage regular noncycle pairs; later special and donor receipts
are checked not to use any such edge. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)

def CrossDebitSafe (E : List (Edge (m+1+p))) : Prop :=
  ∀ i j x y,Orientation.name ((Z.regLoc i).toFun x,(Z.regLoc j).toFun y)∈E.map Subtype.val →
    Z.selectedPair C i j

theorem cross_safe_of_policy {B : Graph (m+1+p)} {E : List (Edge (m+1+p))}
    (sub : E⊆(OrdinaryPolicy.applyTo B Z.fringeLabels (Z.safeHost (Z.selectedPair C))).edges) :
    Z.CrossDebitSafe C E := by
  intro i j x y em
  obtain ⟨e,em,key⟩ := List.mem_map.mp em
  let u := (Z.regLoc i).toFun x
  let v := (Z.regLoc j).toFun y
  have neq : u≠v := by
    intro same
    have ep : Orientation.name (Edge.low e,Edge.high e)=Orientation.name (u,v) := by
      rw [Orientation.name,ite_eq_left (show (Edge.low e).val≤(Edge.high e).val from Nat.le_of_lt e.property)]
      exact key
    rcases Leaf.sorted_name_inj ep with ⟨a,b⟩|⟨a,b⟩
    · exact Edge.low_ne_high e (a.trans (same.trans b.symm))
    · exact Edge.low_ne_high e (a.trans (same.symm.trans b.symm))
  have eq : e=Edge.ofDistinct u v neq := Subtype.ext (key.trans (Leaf.name_ofDistinct neq).symm)
  subst e
  have way : let e := Edge.ofDistinct u v neq
      (u=e.low ∧ v=e.high) ∨ (u=e.high ∧ v=e.low) := by
    dsimp only
    unfold Edge.ofDistinct
    split
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  have base : (OrdinaryPolicy.applyTo B Z.fringeLabels (Z.safeHost (Z.selectedPair C))).Adj u v :=
    ⟨Edge.ofDistinct u v neq,sub em,way⟩
  have supported := (OrdinaryPolicy.adj_policy.mp base).2
  have safe := (supported.resolve_left (Z.reg_addr_fringe i x)).resolve_left (Z.reg_addr_fringe j y)
  obtain ⟨a,b,z,t,az,bt,ok⟩ := Z.safe_host_sound (fun _ _ => pair_symm _ C) safe
  exact (Z.reg_addr_pairwise az) ▸ (Z.reg_addr_pairwise bt) ▸ ok

theorem degree_of_early_and_ordinary
    (early : List (Edge (m+1+p))) (earlyND : early.Nodup)
    (ordinary : Graph (m+1+p)) (later : List (Edge (m+1+p)))
    (earlySafe : Z.CrossDebitSafe C early)
    (laterNoCross : ∀ e∈later,¬Z.noncycleRegular e.low e.high)
    (x : Fin (m+1+p)) :
    (Z.physicalDamage (Z.physicalPriorNames (early++ordinary.edges++later))).degree x≤
      (Z.priorSafeDamage C early earlyND).degree x+ordinary.degree x := by
  let paid := Z.physicalPriorNames (early++ordinary.edges++later)
  let dmg := Z.physicalDamage paid
  let old := Z.priorSafeDamage C early earlyND
  have sub : dmg.edges⊆(old.edges++ordinary.edges) := by
    intro e em
    obtain ⟨geo,hit⟩ := (Z.mem_physical_damage paid).mp em
    unfold paid physicalPriorNames at hit
    rcases List.mem_append.mp hit with mm|internal
    · obtain ⟨f,fm,eq⟩ := List.mem_map.mp mm
      have same : f=e := Subtype.ext eq
      subst f
      rcases List.mem_append.mp fm with fm|fm
      · rcases List.mem_append.mp fm with orig|now
        · apply List.mem_append_left _
          obtain ⟨i,j,u,v,eu,ev,ne,_,_⟩ := geo
          have names : Orientation.name (e.low,e.high)=e.val := by
            have ne' : e.low.val≤e.high.val := Nat.le_of_lt e.property
            rw [Orientation.name,ite_eq_left ne']
            rfl
          have named : Orientation.name ((Z.regLoc i).toFun u,(Z.regLoc j).toFun v)∈early.map Subtype.val := by
            rw [eu,ev,names]
            exact List.mem_map.mpr ⟨e,orig,rfl⟩
          have safe := earlySafe i j u v named
          have sa : (Z.safeHost (Z.selectedPair C)).Adj e.low e.high :=
            Z.safe_host_complete (fun _ _ => pair_symm _ C) e.low_ne_high ⟨i,j,u,v,eu,ev,safe⟩
          have eKey : Edge.ofDistinct e.low e.high e.low_ne_high=e :=
            Subtype.ext ((Leaf.name_ofDistinct _).trans names)
          have yes := (Z.safeHost (Z.selectedPair C)).mem_edge_of_adj e.low_ne_high sa
          exact List.mem_filter.mpr ⟨orig,decide_eq_true (eKey ▸ yes)⟩
        · exact List.mem_append_right _ now
      · exact False.elim (laterNoCross e fm geo)
    · obtain ⟨i,j,u,v,eu,ev,ne,_,_⟩ := geo
      have names : Orientation.name (e.low,e.high)=e.val := by
        have ne' : e.low.val≤e.high.val := Nat.le_of_lt e.property
        rw [Orientation.name,ite_eq_left ne']
        rfl
      exact False.elim (Z.settled_internal_noncycle ne u v (by rw [eu,ev,names]; exact internal))
  have ndf : (dmg.edges.filter (Graph.incident x)).Nodup := dmg.nodup.filter _
  have length := ndf.length_le_of_subset
    (l₂:=(old.edges++ordinary.edges).filter (Graph.incident x)) (fun {_} h => by
      have hm := List.mem_filter.mp h
      exact List.mem_filter.mpr ⟨sub hm.1,hm.2⟩)
  rw [List.filter_append,List.length_append] at length
  exact length

theorem replay_prior (early : List (Edge (m+1+p))) (earlyND : early.Nodup)
    (ordinary : Graph (m+1+p)) (later : List (Edge (m+1+p)))
    (earlySafe : Z.CrossDebitSafe C early)
    (ordinarySupport : ordinary.edges⊆(Z.ordinaryStock C early).edges)
    (laterNoCross : ∀ e∈later,∀ i j x y,
      (Z.regLoc i).toFun x=e.low→(Z.regLoc j).toFun y=e.high→i=j)
    (noRepeat : (Z.physicalPriorNames (early++ordinary.edges++later)).Nodup)
    (total : (early++ordinary.edges++later).length+
      Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
        (Edge.complete (m+1+p)).length)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
      Orientation.name (x,y)∈(early++ordinary.edges++later).map Subtype.val)
    (c₀ c₁ : Nat)
    (boardOld : ∀ i x,(Z.priorSafeDamage C early earlyND).degree ((Z.regLoc i).toFun x)≤c₀)
    (boardNew : ∀ i x,ordinary.degree ((Z.regLoc i).toFun x)≤c₁) :
    Z.OriginalPrior C (early++ordinary.edges++later) (c₀+c₁) := by
  have stock := Z.cross_safe_of_policy C ordinarySupport
  refine ⟨noRepeat,fringe,total,?_,?_⟩
  · intro i j x y ne h
    rw [List.map_append,List.map_append] at h
    have safe : Z.selectedPair C i j := by
      rcases List.mem_append.mp h with h|h
      · exact (List.mem_append.mp h).elim (earlySafe i j x y) (stock i j x y)
      · obtain ⟨e,em,key⟩ := List.mem_map.mp h
        let u := (Z.regLoc i).toFun x
        let v := (Z.regLoc j).toFun y
        have shape : (Edge.low e=u ∧ Edge.high e=v) ∨ (Edge.low e=v ∧ Edge.high e=u) := by
          have eq : Orientation.name (Edge.low e,Edge.high e)=e.val := by
            have ne' : (Edge.low e).val≤(Edge.high e).val := Nat.le_of_lt e.property
            rw [Orientation.name,ite_eq_left ne']
            rfl
          exact Leaf.sorted_name_inj (eq.trans key)
        exact False.elim (shape.elim
          (fun a => ne (laterNoCross e em i j x y a.1.symm a.2.symm))
          (fun a => ne.symm (laterNoCross e em j i y x a.1.symm a.2.symm)))
    obtain ⟨e,ok,ends⟩ := safe
    exact ⟨_,List.get_mem _ e,by rwa [index_exact],ends⟩
  · intro i x
    have none (e : Edge (m+1+p)) (em : e∈later) : ¬Z.noncycleRegular e.low e.high := by
      rintro ⟨i,j,a,b,au,bu,ne,_,_⟩
      exact ne (laterNoCross e em i j a b au bu)
    exact Nat.le_trans (Z.degree_of_early_and_ordinary C early earlyND ordinary later earlySafe none _)
      (Nat.add_le_add (boardOld i x) (boardNew i x))

/-- A successful run of the actual ordinary replay supplies its host
support and its complete degree receipt without new side conditions. -/
theorem replay_prior_from_installed {O : Family c} {spare I T e : Nat}
    {raw : RawLedger O n spare (n/(2*I)) T (gap e)}
    {H : Graph (m+1+p)} {B : PhysicalOrdinaryInput raw H}
    {early : List (Edge (m+1+p))} (nd : early.Nodup) {zone : List (Fin (m+1+p))} {cut : Nat}
    (bank : Z.OrdinaryBank C B early zone cut)
    (own : (i : Fin raw.ordinaryCount)→Edge (raw.ordinary i).order→Bool)
    (U : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=early) (zone:=zone) own raw.ordinaryCount)
    {th : Nat} (complete : WholeInvariant own bank th raw.ordinaryCount U)
    (later : List (Edge (m+1+p))) (c₀ : Nat)
    (earlySafe : Z.CrossDebitSafe C early)
    (laterNoCross : ∀ e∈later,∀ i j x y,
      (Z.regLoc i).toFun x=e.low→(Z.regLoc j).toFun y=e.high→i=j)
    (noRepeat : (Z.physicalPriorNames (early++U.debit.spent.edges++later)).Nodup)
    (total : (early++U.debit.spent.edges++later).length+
      Series (fun i => totalEdges (BlockClass.originalBlock G (Z.regBlock i) (Z.regRow i).len))=
        (Edge.complete (m+1+p)).length)
    (fringe : ∀ x∈Z.fringeLabels,∀ y∈Z.fringeLabels,x≠y→
      Orientation.name (x,y)∈(early++U.debit.spent.edges++later).map Subtype.val)
    (boardOld : ∀ i x,(Z.priorSafeDamage C early nd).degree ((Z.regLoc i).toFun x)≤c₀) :
    Z.OriginalPrior C (early++U.debit.spent.edges++later) (c₀+(th+cut)) :=
  Z.replay_prior C early nd U.debit.spent later earlySafe U.debit.physical laterNoCross
    noRepeat total fringe c₀ (th+cut) boardOld
    (fun i x => complete.degree _ (Z.block_labels_mem.mpr ⟨i,List.mem_finRange _,x,rfl⟩))

end BHPT.SmallCore.Regular.Layout
