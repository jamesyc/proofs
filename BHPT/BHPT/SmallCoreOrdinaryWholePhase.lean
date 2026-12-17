module
public import BHPT.SmallCoreOrdinarySetup
public import BHPT.SmallCoreOrdinaryReplayCaps

@[expose] public section

/-! Native sequential ordinary phase using immutable physical seeds.
The actual previous debit determines busy labels, and the replay
itself preserves the regular degree and unspent future seed invariants. -/
namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SlotJoin
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {q : Fin (withoutCycle Z.l).edges.length→Rat} {lo : ∀ e,0≤q e} {hi : ∀ e,q e≤1}
variable (C : (nativeShares (withoutCycle Z.l) q lo hi).Choice)
variable {O : Family c} {spare I T e : Nat}
    {raw : RawLedger O n spare (n/(2*I)) T (gap e)}
variable {H : Graph (m+1+p)} (B : PhysicalOrdinaryInput raw H)

variable (earlier : List (Edge (m+1+p))) (zone : List (Fin (m+1+p))) (cut : Nat)

structure OrdinaryBank where
  plan : ∀ i : Fin raw.ordinaryCount,(B.slots i).SourcePlan cut
  seed : ∀ i,Z.OrdinarySeed C raw (plan i) earlier zone
  roster : List (Fin (m+1+p))
  included : ∀ i v,v∈(plan i).done++(plan i).high→(seed i).map.image v∈roster
  interGuest : ∀ i j,i≠j→∀ v∈(plan i).done++(plan i).high,
    ∀ w∈(plan j).done++(plan j).high,(seed i).map.image v≠(seed j).map.image w

namespace OrdinaryBank
variable {Z C B earlier zone cut} (K : Z.OrdinaryBank C B earlier zone cut)

theorem off_zone (zoneFringe : zone⊆Z.fringeLabels) (i : Fin raw.ordinaryCount)
    (v : Fin (raw.ordinary i).order) (live : v∈(K.plan i).done++(K.plan i).high) :
    (K.seed i).map.image v∉zone := by
  rcases List.mem_append.mp live with done|high
  · have rr := (K.seed i).anchored v done
    obtain ⟨j,_,u,eq⟩ := Z.block_labels_mem.mp rr
    exact fun h => Z.reg_addr_fringe j u (eq.symm ▸ zoneFringe h)
  · exact ((K.seed i).highBank v high).2

end OrdinaryBank

variable {Z C B earlier zone cut}
variable (K : Z.OrdinaryBank C B earlier zone cut)
variable (own : (i : Fin raw.ordinaryCount)→Edge (raw.ordinary i).order→Bool)

abbrev WholeState (s : Nat) :=
  OrdinaryReplay.State (p:=passive (totalEdges raw.ordinary) n)
    (Z.ordinaryStock C earlier) zone (raw.row B.rows.rows) B.slots own s

structure WholeInvariant (K : Z.OrdinaryBank C B earlier zone cut) (threshold : Nat)
    (s : Nat) (U : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=earlier) (zone:=zone) own s) : Prop where
  degree : ∀ x∈Z.regLabels,U.debit.spent.degree x≤threshold+cut
  future : ∀ (i : Fin raw.ordinaryCount),s≤i.val → ∀ x∈(K.plan i).done++(K.plan i).high,
    ∀ e∈U.debit.spent.edges,¬endpoint e ((K.seed i).map.image x)
  rowComplete : (∀ i e,e∈(B.slots i).slots→own i e=true)→
    ∀ i : Fin raw.ordinaryCount,i.val<s→raw.row B.rows.rows i⊆U.debit.spent.edges

  /-- The only fringe images are prescribed row slots and tagged high seeds. -/
  site : ∀ t∈U.history,∀ v,t.embed.image v∈Z.regLabels ∨ t.embed.image v∈zone ∨
    (v∈(K.plan t.i).high ∧ t.embed.image v=(K.seed t.i).map.image v)

theorem ordinary_whole_phase (oldND : earlier.Nodup) (zoneFringe : zone⊆Z.fringeLabels)
    (physical : H.edges⊆(Z.ordinaryStock C earlier).edges)
    (rowSupport : ∀ e∈H.edges,e.low∈zone ∧ e.high∈zone)
    (cross : ∀ y∈zone,∀ x∈Z.regLabels,(Z.ordinaryStock C earlier).Adj y x)
    (threshold earlyCap : Nat) (lowThreshold : 0<threshold)
    (earlierCap : ∀ j : Fin Z.l,∀ x : Fin (width n R),
      (Z.priorSafeDamage C earlier oldND).degree ((Z.regLoc j).toFun x)≤earlyCap)
    (large : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (I0 : 0<I) (eRoom : ordinaryGeometryDen (64*I)≤e)
    (nRoom : ordinaryGeometryDen (64*I)≤n) (big : 10^37*(64*I)≤n)
    (net : K.roster.length+(2*totalEdges raw.ordinary)/threshold+
      (threshold+cut)+earlyCap+n/10000≤n/50) :
    ∃ U : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=earlier) (zone:=zone) own raw.ordinaryCount,
      WholeInvariant own K threshold raw.ordinaryCount U := by
  let base := Z.ordinaryStock C earlier
  have K0 : 0<64*I := Nat.mul_pos (by decide) I0
  refine B.replay base zone physical rowSupport I0 own (WholeInvariant own K threshold)
    ⟨by simp [OrdinaryReplay.start,OrdinaryDebit.empty,Graph.degree],
      by simp [OrdinaryReplay.start,OrdinaryDebit.empty],
      fun _ _ ii => False.elim (Nat.not_lt_zero _ ii),by simp [OrdinaryReplay.start]⟩ ?_
  intro s U inv hi
  let i : Fin raw.ordinaryCount := ⟨s,hi⟩
  let row := raw.row B.rows.rows i
  let otherBan := K.roster++U.debit.busy threshold
  have supports (j : Fin raw.ordinaryCount) : vertices (raw.row B.rows.rows j)⊆zone := by
    intro a am
    obtain ⟨edge,em,aHit⟩ := mem_vertices.mp am
    have xy := rowSupport edge (B.available j em)
    rcases aHit with rfl|rfl
    · exact xy.1
    · exact xy.2
  have budget : otherBan.length+(threshold+cut)+earlyCap+n/10000≤n/50 := by
    have m := U.other_ban_bound K.roster threshold lowThreshold
    change otherBan.length≤_ at m
    omega
  let A := build_ordinary_setup (K.plan i) oldND zoneFringe (K.seed i) U.debit row
    (supports i) cross (inv.future i (Nat.le_refl _)) otherBan (threshold+cut) earlyCap
    inv.degree earlierCap large host thin K0 eRoom nRoom big budget
  refine ⟨A,fun result => ?_⟩
  let U' := OrdinaryReplay.advance U hi (fun hu => B.extras i hu)
    supports (fun i j ne e ei ej => B.apart i j ne e ei ej) result
  refine ⟨?_,?_,?_,?_⟩
  · intro x xm
    have boost := result.new_core_cap (own i) threshold cut inv.degree
      (fun z h => List.mem_append_right _ h) (K.plan i).validLow x xm
    change (List.filter (Graph.incident x)
      (U.debit.spent.edges++(result.install.full.paymentGraph (own i)).edges)).length≤threshold+cut
    rw [List.filter_append,List.length_append]
    exact boost
  · intro j js y ym e em
    have ne : i≠j := by
      intro eq
      have v := congrArg Fin.val eq
      change s=j.val at v
      omega
    change e∈U.debit.spent.edges++(result.install.full.paymentGraph (own i)).edges at em
    rcases List.mem_append.mp em with old|new
    · exact inv.future j (Nat.le_trans (Nat.le_succ _) js) y ym e old
    · change e∈result.install.full.payment (own i) at new
      let a := (K.seed j).map.image y
      have bg : a∈K.roster := K.included j y ym
      have fz := K.off_zone zoneFringe j y ym
      have no := result.protect_future (own i) [a]
        (fun v vm => (List.mem_singleton.mp vm).symm ▸ fz)
        (fun {_} am => List.mem_append_left _ ((List.mem_singleton.mp am).symm ▸ bg))
        (by
          intro x xm ho
          change (K.seed i).map.image x∈[a] at ho
          exact K.interGuest i j ne x xm y ym (List.mem_singleton.mp ho))
        new a List.mem_cons_self
      exact no
  · intro allOwned j js e em
    change e∈U.debit.spent.edges++(result.install.full.paymentGraph (own i)).edges
    by_cases before : j.val<s
    · exact List.mem_append_left _ (inv.rowComplete allOwned j before em)
    · have eq : i=j := Fin.ext (by change s=j.val; omega)
      subst j
      obtain ⟨src,_,rfl⟩ := List.mem_map.mp (result.install.rowPaid.mem_iff.mpr em)
      have hs := PartialEmbedding.mem_ownedSource.mp src.property
      have ownSource : src.val∈PartialEmbedding.ownedSource (raw.ordinary i).graph
          ((B.slots i).outside++vertices (B.slots i).slots) (own i) :=
        PartialEmbedding.mem_ownedSource.mpr
          ⟨hs.1,hs.2.1,hs.2.2.1,allOwned i _ (of_decide_eq_true hs.2.2.2)⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨src.val,ownSource⟩,List.mem_attach _ _,rfl⟩)

  · intro t ht v
    rcases List.mem_append.mp ht with old|new
    · exact inv.site t old v
    have eq := List.mem_singleton.mp new
    subst t
    change result.install.full.image v∈Z.regLabels ∨ result.install.full.image v∈zone ∨
      (v∈(K.plan i).high ∧ result.install.full.image v=(K.seed i).map.image v)
    rcases List.mem_append.mp ((B.slots i).fills v) with out|slot
    · rw [result.install.retained v out]
      rcases List.mem_append.mp ((A.cover v).mp out) with low|high
      · rcases List.mem_append.mp low with done|pending
        · rw [result.seedKeeps v (List.mem_append_left _ done)]
          exact .inl ((K.seed i).anchored v done)
        · exact .inl (result.pendingPool v pending)
      · exact .inr (.inr ⟨high,result.seedKeeps v (List.mem_append_right _ high)⟩)
    · exact .inr (.inl (supports i (result.install.slot_image (B.slots i) slot)))

theorem WholeInvariant.rows_finish {threshold : Nat}
    {U : WholeState (Z:=Z) (C:=C) (B:=B) (earlier:=earlier) (zone:=zone) own raw.ordinaryCount}
    (I : WholeInvariant own K threshold raw.ordinaryCount U)
    (owned : ∀ i e,e∈(B.slots i).slots→own i e=true) (npos : 0<n) :
    H.edges⊆U.debit.spent.edges := by
  intro e em
  have mem := B.rows.exact.mem_iff.mpr em
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
  let i := j.castLE (raw.ordinary_count npos).1
  apply I.rowComplete owned i i.isLt
  exact (raw.row_exact npos B.rows.rows j).symm ▸ hit

end BHPT.SmallCore.Regular.Layout
