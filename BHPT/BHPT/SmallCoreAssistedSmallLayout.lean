module
public import BHPT.SmallCoreAssistedProjectedStock
public import BHPT.SmallCoreAssistedSmallNativeRun
public import BHPT.SmallCoreAssistedClosedFrames
public import BHPT.SmallCoreClosedFrameBounds
public import BHPT.SmallCoreExceptionalDonorRates
public import BHPT.SmallCoreRegularFringeReplay
public import BHPT.SmallCoreAssistedPanelOwnership

@[expose] public section

namespace BHPT.SmallCore.Assisted.PeelRun
variable {A : Fin w→Tree} {P L C : List (Fin w)} {E : List (Edge w)}
theorem remain_sublist_native (R : PeelRun A P L C E) : C.Sublist L := by
  induction R with
  | stop => exact List.Sublist.refl _
  | remove _ _ _ _ _ ih => exact ih.trans List.erase_sublist
end BHPT.SmallCore.Assisted.PeelRun

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

abbrev panelOrder (C : List (Fin (m+1+p))) := (Z.exceptionPassive++C).length

/-- Receipt for the complete native small-remainder subsystem. It
retains the already-fixed list of original guests and the checked
placement/ticket transcript, alongside the ordinary rows. -/
structure SmallPanelReceipt (C : List (Fin (m+1+p))) (b K : Nat) where
  E : List (Edge (m+1+p))
  H : Graph (m+1+p)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits E
  available : H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges
  ends : ∀ e∈H.edges,e.low∈Z.exceptionalLabels ∧ e.high∈Z.exceptionalLabels
  rows : PassiveRows H p
  params : IterationParameters (Z.exceptionPassive++C) Z.restLabels (Z.panelOrder C) n b C.length
  jobs : List (ClosedGuest Z.exceptionalFamily (Z.panelOrder C) K n b)
  names : jobs.map ClosedGuest.id=C
  first : IterationStock params jobs 0
  last : IterationStock params ([] : List (ClosedGuest Z.exceptionalFamily (Z.panelOrder C) K n b)) C.length
  checked : ClosedTransfers params first last
  HExact : H=last.ledger.physical.residual
  panelExact : ∀ e, e∈(debitForest (cliqueZone (Z.exceptionActive++Z.exceptionPassive))
    (Z.internalDebits++E)).edges↔e∈H.edges

/-- Absolute leaf threshold and headroom for actual native donors. -/
structure SmallLeafRates (C : List (Fin (m+1+p))) where
  threshold : Nat
  bump : Nat
  maxSize : Nat
  positive : 0<threshold
  ratio : C.length*maxSize≤threshold*(Z.restLabels.length/100)
  size : ∀ x∈C,(Z.exceptionalFamily x).size≤maxSize
  cap : Z.panelOrder C≤bump

/-- Given the actual maximal peel and explicit raw scalar inputs, construct
the complete small-panel chronology and final physical ordinary rows.
No local start graph or source witness is part of the input. -/
theorem small_layout_rows_full {C : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (leafRates : Option (Z.SmallLeafRates C)) (b K : Nat) (n0 : 0<n) (b0 : 0<b) (Klarge : 3000000000000≤K) (p0 : 0<p)
    (shape : 8*C.length≤p) (bigQ : 2000000≤Z.panelOrder C)
    (fit : Z.panelOrder C≤Z.restLabels.length)
    (tinyB : 600000000000000000*b≤n) (tinyKb : 100*(K*b)≤n)
    (tinyW : width n R≤Z.restLabels.length/1000) (bFit : b≤Z.restLabels.length/1000)
    (mass : 20000020*Z.panelOrder C≤n)
    (size : ∀ x∈C,2≤(Z.exceptionalFamily x).size ∧ n≤2*(Z.exceptionalFamily x).size)
    (coreBound : ∀ x∈C,(Z.exceptionalFamily x).coreLabels.length≤b ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤b) :
    ∃ A : Z.SmallPanelReceipt C b K,
      A.E.Perm (D₀++A.checked.dates.flatMap ClosedTransfers.bill) ∧
      (∀ e∈A.checked.dates.flatMap ClosedTransfers.bill,onPanel (Z.exceptionPassive++C++Z.restLabels) e) ∧
      (∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++A.E) Z.restLabels x).length≤Z.restLabels.length/10+b) ∧
      (∀ L,leafRates=some L →
        (∀ y,forestLoad (A.checked.newTipCharge A.params) y≤L.threshold+L.bump) ∧
        BHPT.SmallCore.mass (A.checked.newTipCharge A.params) Prod.snd≤C.length*L.maxSize ∧ A.checked.ExactBook) ∧
      pairHeads (roundArcs A.jobs)⊆Z.exceptionPassive++C ∧
      A.first.booked=[] ∧ A.checked.newCore.length≤C.length*b ∧
      (∀ e∈A.last.ledger.physical.paid,onPanel (Z.exceptionPassive++C) e) ∧
      A.first.ledger.physical.paid=[] := by
  let Q := Z.exceptionPassive++C
  let W := Z.restLabels
  let Q₀ := Z.exceptionActive++Z.exceptionPassive
  have origND := Z.exception_separate
  have qNd1 : (C++Z.exceptionPassive).Nodup :=
    (List.nodup_append.mp origND).1.sublist (peel.remain_sublist_native.append_right Z.exceptionPassive)
  have qNd : Q.Nodup := List.perm_append_comm.nodup_iff.mp qNd1
  have wNd : W.Nodup := (List.nodup_append.mp origND).2.1
  have qi : Q⊆Q₀ := fun _ h => (List.mem_append.mp h).elim (List.mem_append_right _)
    (fun a => List.mem_append_left _ (peel.remain a))
  have disjoint : ∀ x∈W,x∉Q := fun x hx h =>
    (List.nodup_append.mp origND).2.2 x (qi h) x hx rfl
  have passive : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  have ratio : 9*C.length≤Q.length := by change _≤(Z.exceptionPassive++C).length; simp only [List.length_append,passive]; omega
  have smallCore : 100*b≤n := Nat.le_trans (Nat.mul_le_mul_right b (by decide)) tinyB
  obtain ⟨jobs,names,gn,gi⟩ := compile_small_roster peel n b K qNd (passive.symm ▸ shape)
    size b0 coreBound smallCore tinyKb mass (Nat.le_trans (by decide) bigQ) (by omega)
  obtain ⟨init,ignored,native,nd,on,ignoredOff,initLen,initDegree⟩ :=
    Z.peeled_projected_stock peel prior edges tinyW
  obtain ⟨safe,h₀,hq,hw⟩ := init_early_from_W disjoint on
  let params := small_parameters Q W n b C.length init.length qNd wNd disjoint ratio bigQ fit n0
    tinyB bFit initLen
  let first := IterationStock.start params jobs (by simpa only [List.length_map] using congrArg List.length names)
    init nd safe gn (Nat.le_refl _) (by simpa only [h₀] using Nat.zero_le params.startMass)
    (fun x hx => by rw [hq x hx]; exact Nat.le_refl _)
    (fun x _ => Nat.le_trans (initDegree x) (by
      change width n R≤W.length/10+b
      have q := tinyW
      change width n R≤W.length/1000 at q
      omega))
    (fun x hx => by rw [hw x hx]; exact Nat.zero_le _)
  have bill : (Z.internalDebits++E).Perm (ignored++(first.ledger.core++first.ledger.physical.paid)) := by
    simpa only [first,IterationStock.start,ClosedLedger.start,AssistedPayments.start,
      AssistedPayments.paid,List.flatten_nil,List.append_nil] using native
  have present (j : ClosedGuest Z.exceptionalFamily (Z.panelOrder C) K n b) (hj : j∈jobs) : j.id∈C := by
    exact Eq.mp (congrArg (fun a : List (Fin (m+1+p)) => j.id∈a) names)
      (List.mem_map.mpr ⟨j,hj,rfl⟩)
  have outcome :
      ∃ last : IterationStock params ([] : List (ClosedGuest Z.exceptionalFamily (Z.panelOrder C) K n b)) C.length,
      ∃ trace : ClosedTransfers params first last,
        ∀ L,leafRates=some L →
          (∀ y,forestLoad (trace.newTipCharge params) y≤L.threshold+L.bump) ∧
          BHPT.SmallCore.mass (trace.newTipCharge params) Prod.snd≤C.length*L.maxSize ∧ trace.ExactBook := by
    cases leafRates with
    | none =>
      obtain ⟨last,⟨trace⟩⟩ := run_closed_ledger params Klarge jobs first gn gi
        (fun j hj => coreBound _ (present j hj))
      exact ⟨last,trace,fun _ h => by cases h⟩
    | some L =>
      have room : 1+params.donorBanCap+W.length/100+(Z.panelOrder C)/1000+b+2+
          max (params.donorThreshold+b) params.panelDegree+2*params.panelDegree≤W.length := by
        change 1+W.length/10+W.length/100+(Z.panelOrder C)/1000+b+2+
          max (W.length/10+b) (W.length/1000)+2*(W.length/1000)≤W.length
        rw [Nat.max_eq_left (by omega : W.length/1000≤W.length/10+b)]
        change Z.panelOrder C≤W.length at fit
        change b≤W.length/1000 at bFit
        omega
      have valid (g : ClosedGuest Z.exceptionalFamily (Z.panelOrder C) K n b) (hm : g∈jobs) :
          (Z.exceptionalFamily g.id).coreLabels.length≤b ∧
          (Z.exceptionalFamily g.id).coreGraph.edges.length≤b ∧
          2≤(Z.exceptionalFamily g.id).size ∧ (Z.exceptionalFamily g.id).size≤L.maxSize ∧
          ∀ u,tipCount (Z.exceptionalFamily g.id) u≤L.bump := by
        have gmem := present g hm
        have each := coreBound g.id gmem
        refine ⟨each.1,each.2,(size g.id gmem).1,L.size g.id gmem,?_⟩
        intro u
        exact Nat.le_trans (Nat.le_of_lt (by simpa [panelOrder,List.length_append,Nat.add_comm] using peel.closed g.id gmem u)) L.cap
      obtain ⟨last,trace,loads,used,book⟩ := run_closed_ledger_exact_book params Klarge jobs first []
        L.threshold L.bump L.maxSize (W.length/100) L.positive L.ratio room (Nat.zero_le _)
        (fun _ => Nat.zero_le _) gn gi valid
      refine ⟨last,trace,?_⟩
      intro B eq
      cases eq
      exact ⟨by simpa only [List.append_nil] using loads,
        by simpa only [List.append_nil] using used,book⟩
  obtain ⟨last,trace,weighted⟩ := outcome
  have out : (Q++W)⊆Z.outerLabels := fun _ h => (List.mem_append.mp h).elim
    (fun q => List.mem_append_left _ (qi q)) (List.mem_append_right _)
  obtain ⟨later,⟨checked⟩,paid⟩ := prior.replay_small_assisted_outside Z trace bill gi out ignoredOff
  obtain ⟨rows⟩ := closed_ordinary_rows last (passive.symm ▸ p0) (passive.symm ▸ shape)
  have r : PassiveRows last.ledger.physical.residual p := by simpa only [passive] using rows
  refine ⟨⟨later,last.ledger.physical.residual,checked,?_,?_,r,params,jobs,names,first,last,trace,rfl,?_⟩,?_,?_,?_,
    weighted,gi,rfl,?_,fun e em => clique_iff_onPanel.mp (last.ledger.physical.physical em),rfl⟩
  · intro e hm
    have he := mem_debitForest.mp hm
    have on := clique_iff_onPanel.mp he.1
    refine mem_debitForest.mpr ⟨Edge.mem_complete _,fun seen => ?_⟩
    rcases List.mem_append.mp (paid.mem_iff.mp seen) with out|inside
    · exact ignoredOff e out ⟨List.mem_append_left _ on.1,List.mem_append_left _ on.2⟩
    · exact (List.mem_append.mp inside).elim (fun k => last.ledger.safe e k he.1) he.2
  · intro e he
    have b := clique_iff_onPanel.mp (mem_debitForest.mp he).1
    exact ⟨qi b.1,qi b.2⟩

  · intro e
    have initial : (Z.internalDebits++E)⊆(Z.internalDebits++later) := by
      intro f h
      rcases List.mem_append.mp (native.mem_iff.mp h) with o|inCore
      · exact paid.mem_iff.mpr (List.mem_append_left _ o)
      · have firstCore : f∈first.ledger.core := inCore
        have laterCore : f∈last.ledger.core :=
          trace.exact_core_split.symm ▸ List.mem_append_left _ firstCore
        exact paid.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ laterCore))
    have peelGone : D₀⊆(Z.internalDebits++later) := fun _ h =>
      initial (List.mem_append_right _ (edges.mem_iff.mpr h))
    constructor
    · intro live
      have all := mem_debitForest.mp live
      have survivor : e∈(debitForest (cliqueZone Q₀) D₀).edges :=
        mem_debitForest.mpr ⟨all.1,fun h => all.2 (peelGone h)⟩
      have pair := clique_iff_onPanel.mp ((peel.residual_edges (List.nodup_append.mp origND).1 e).mp survivor)
      have inQ : onPanel Q e := ⟨List.mem_append.mp pair.1 |>.elim (List.mem_append_right _)
        (List.mem_append_left _),List.mem_append.mp pair.2 |>.elim (List.mem_append_right _)
        (List.mem_append_left _)⟩
      exact mem_debitForest.mpr ⟨clique_iff_onPanel.mpr inQ,fun h =>
        all.2 (paid.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ h)))⟩
    · intro h
      have he := mem_debitForest.mp h
      have on := clique_iff_onPanel.mp he.1
      refine mem_debitForest.mpr ⟨clique_iff_onPanel.mpr ⟨qi on.1,qi on.2⟩,fun seen => ?_⟩
      rcases List.mem_append.mp (paid.mem_iff.mp seen) with out|inside
      · exact ignoredOff e out ⟨List.mem_append_left _ on.1,List.mem_append_left _ on.2⟩
      · exact (List.mem_append.mp inside).elim (fun k => last.ledger.safe e k he.1) he.2

  · have before := edges.append_left Z.internalDebits
    have standard := before.symm.trans native
    have firstSame : first.ledger.core=init := rfl
    have noStars : first.ledger.physical.paid=[] := rfl
    have newBills := trace.dates_invoice
    rw [noStars,List.nil_append] at newBills
    have combined := paid
    rw [trace.exact_core_split,firstSame,List.append_assoc] at combined
    have join : (ignored++(init++(trace.newCore++last.ledger.physical.paid))).Perm
        (Z.internalDebits++(D₀++trace.dates.flatMap ClosedTransfers.bill)) := by
      have q := (newBills.symm.append_left (ignored++init)).trans
        (standard.symm.append_right (trace.dates.flatMap ClosedTransfers.bill))
      simpa only [List.append_assoc] using q
    exact (List.perm_append_left_iff Z.internalDebits).mp (combined.trans join)
  · have noStars : first.ledger.physical.paid=[] := rfl
    have newBills := trace.dates_invoice
    rw [noStars,List.nil_append] at newBills
    have all := trace.core_support (fun e em =>
      ⟨List.mem_append_right _ (on e em).1,List.mem_append_right _ (on e em).2⟩) gi
    intro e em
    rcases List.mem_append.mp (newBills.mem_iff.mp em) with inCore|inStar
    · exact all e (trace.exact_core_split.symm ▸ List.mem_append_right _ inCore)
    · have sides := clique_iff_onPanel.mp (last.ledger.physical.physical inStar)
      exact ⟨List.mem_append_left _ sides.1,List.mem_append_left _ sides.2⟩
  · intro x xm
    have none := targets_into_empty ignored W x xm (fun e hm h =>
      ignoredOff e hm ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩)
    have noStars := targets_into_empty last.ledger.physical.paid W x xm (fun e hm h =>
      disjoint _ h.1 (clique_iff_onPanel.mp (last.ledger.physical.physical hm)).1)
    have measure := (targets_into_perm paid W x).length_eq
    conv at measure => rhs; rw [target_into_append,none,List.nil_append,target_into_append,noStars,List.append_nil]
    change (targetsInto (Z.internalDebits++later) W x).length≤_
    rw [measure]
    exact last.donorDegree x xm

  · have size := last.edgeCount
    rw [trace.exact_core_split,List.length_append] at size
    change init.length+trace.newCore.length≤init.length+C.length*b at size
    exact Nat.le_of_add_le_add_left size


theorem small_layout_rows_planned {C : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (leafRates : Option (Z.SmallLeafRates C)) (b K : Nat) (n0 : 0<n) (b0 : 0<b) (Klarge : 3000000000000≤K) (p0 : 0<p)
    (shape : 8*C.length≤p) (bigQ : 2000000≤Z.panelOrder C)
    (fit : Z.panelOrder C≤Z.restLabels.length)
    (tinyB : 600000000000000000*b≤n) (tinyKb : 100*(K*b)≤n)
    (tinyW : width n R≤Z.restLabels.length/1000) (bFit : b≤Z.restLabels.length/1000)
    (mass : 20000020*Z.panelOrder C≤n)
    (size : ∀ x∈C,2≤(Z.exceptionalFamily x).size ∧ n≤2*(Z.exceptionalFamily x).size)
    (coreBound : ∀ x∈C,(Z.exceptionalFamily x).coreLabels.length≤b ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤b) :
    ∃ A : Z.SmallPanelReceipt C b K,
      A.E.Perm (D₀++A.checked.dates.flatMap ClosedTransfers.bill) ∧
      (∀ e∈A.checked.dates.flatMap ClosedTransfers.bill,onPanel (Z.exceptionPassive++C++Z.restLabels) e) ∧
      (∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++A.E) Z.restLabels x).length≤Z.restLabels.length/10+b) ∧
      (∀ L,leafRates=some L→∀ y,forestLoad (A.checked.newTipCharge A.params) y≤
        L.threshold+L.bump) := by
  obtain ⟨A,pay,support,degree,book,_,_,_,_,_⟩ := Z.small_layout_rows_full peel prior edges leafRates
    b K n0 b0 Klarge p0 shape bigQ fit tinyB tinyKb tinyW bFit mass size coreBound
  exact ⟨A,pay,support,degree,fun L h => (book L h).1⟩

theorem small_layout_rows_named {C : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (b K : Nat) (n0 : 0<n) (b0 : 0<b) (Klarge : 3000000000000≤K) (p0 : 0<p)
    (shape : 8*C.length≤p) (bigQ : 2000000≤Z.panelOrder C)
    (fit : Z.panelOrder C≤Z.restLabels.length)
    (tinyB : 600000000000000000*b≤n) (tinyKb : 100*(K*b)≤n)
    (tinyW : width n R≤Z.restLabels.length/1000) (bFit : b≤Z.restLabels.length/1000)
    (mass : 20000020*Z.panelOrder C≤n)
    (size : ∀ x∈C,2≤(Z.exceptionalFamily x).size ∧ n≤2*(Z.exceptionalFamily x).size)
    (coreBound : ∀ x∈C,(Z.exceptionalFamily x).coreLabels.length≤b ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤b) :
    ∃ A : Z.SmallPanelReceipt C b K,
      A.E.Perm (D₀++A.checked.dates.flatMap ClosedTransfers.bill) ∧
      (∀ e∈A.checked.dates.flatMap ClosedTransfers.bill,onPanel (Z.exceptionPassive++C++Z.restLabels) e) ∧
      (∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++A.E) Z.restLabels x).length≤Z.restLabels.length/10+b) := by
  obtain ⟨A,h,k,l,_⟩ := Z.small_layout_rows_planned peel prior edges none b K n0 b0 Klarge p0 shape bigQ fit
    tinyB tinyKb tinyW bFit mass size coreBound
  exact ⟨A,h,k,l⟩

theorem small_layout_rows {C : List (Fin (m+1+p))} {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (b K : Nat) (n0 : 0<n) (b0 : 0<b) (Klarge : 3000000000000≤K) (p0 : 0<p)
    (shape : 8*C.length≤p) (bigQ : 2000000≤Z.panelOrder C)
    (fit : Z.panelOrder C≤Z.restLabels.length)
    (tinyB : 600000000000000000*b≤n) (tinyKb : 100*(K*b)≤n)
    (tinyW : width n R≤Z.restLabels.length/1000) (bFit : b≤Z.restLabels.length/1000)
    (mass : 20000020*Z.panelOrder C≤n)
    (size : ∀ x∈C,2≤(Z.exceptionalFamily x).size ∧ n≤2*(Z.exceptionalFamily x).size)
    (coreBound : ∀ x∈C,(Z.exceptionalFamily x).coreLabels.length≤b ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤b) :
    Nonempty (Z.SmallPanelReceipt C b K) := by
  obtain ⟨A,_,_,_⟩ := Z.small_layout_rows_named peel prior edges b K n0 b0 Klarge p0 shape bigQ fit
    tinyB tinyKb tinyW bFit mass size coreBound
  exact ⟨A⟩

end BHPT.SmallCore.Regular.Layout
