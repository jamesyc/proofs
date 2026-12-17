module
public import BHPT.SmallCoreExceptionalAuxiliaryJoin
public import BHPT.SmallCoreExceptionalAuxiliaryScales
public import BHPT.SmallCoreExceptionalDonorRates

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {U : List (Fin (m+1+p))}
variable (M : AuxMenu Z.exceptionalFamily U n (coreBudget n R) (10^50)
  (U.length+Z.exceptionPassive.length) p (10^30))

/-- Exact original residual restricted to the survivor/passive panel
after the real assisted step, before the ordinary and K_Z stages.
Being off the cut is a physical statement about both endpoints. -/
structure AuxPrefix where
  payment : List (Edge (m+1+p))
  run : Z.EarlyRun Z.hostGraph Z.internalDebits payment
  H : Graph (m+1+p)
  rows : PassiveRows H p
  exactRows : ∀ e,e∈H.edges ↔ e∈(cutZone Z.exceptionPassive M.assisted).edges ∧
    e∈(debitForest Z.hostGraph (Z.internalDebits++payment)).edges
  survives : ∀ e,onPanel (U++Z.exceptionPassive) e→
    e∉(cutZone Z.exceptionPassive M.assisted).edges →
    e∈(debitForest Z.hostGraph (Z.internalDebits++payment)).edges
  rowEnds : ∀ e∈H.edges,e.low∈Z.exceptionAndPassive ∧ e.high∈Z.exceptionAndPassive

theorem AuxPrefix.available (A : Z.AuxPrefix M) :
    A.H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++A.payment)).edges :=
  fun e h => ((A.exactRows e).mp h).2

theorem cross_targets_empty {w : Nat} (E : List (Edge w)) (W C : List (Fin w))
    (x : Fin w) (xw : x∈W) (off : ∀ e∈E,¬crossHits W C e) :
    targetsInto E C x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hm
  obtain ⟨choose,yc⟩ := List.mem_filter.mp hm
  obtain ⟨e,incident,found⟩ := List.mem_map.mp choose
  obtain ⟨es,xHit⟩ := List.mem_filter.mp incident
  have xE : x=e.low ∨ x=e.high := of_decide_eq_true xHit
  exact off e es ⟨⟨x,xw,xE⟩,⟨y,of_decide_eq_true yc,
    found ▸ other_is_endpoint x e⟩⟩

/-- Actual early auxiliary donor book, named to the same guarded
receipt and the exact original peeled edge list. -/
structure AuxPrefixBook (B : Z.AuxPrefix M) (D₀ : List (Edge (m+1+p))) where
  tips : List (Fin (m+1+p)×Nat)
  donors : ExceptionalSelected.DonorMeters (m+1+p)
  degrees : List (Fin (m+1+p)×Nat)
  fromRun : (M.assisted=[] ∧ tips=[] ∧ B.payment.Perm D₀ ∧ donors=⟨[],[],[]⟩ ∧ degrees=[]) ∨
    ∃ A : Z.LargePanelReceipt M,A.last.prev=B.payment ∧ A.H=B.H ∧ A.OriginalSources Z ∧
      tips=A.executed.tipBill ∧ donors=A.executed.donorBook ∧ degrees=A.executed.degreeBook ∧
      B.payment.Perm (D₀++(A.executed.placedCore++A.last.cut.physical.paid))

theorem native_auxiliary_prefix_with_book {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (panelFresh : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (plan : Option (Z.LargeAssistLeafPlan U))
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ B : Z.AuxPrefix M,
      ((M.assisted=[] ∧ B.payment=E) ∨
      ∃ A : Z.LargePanelReceipt M,A.last.prev=B.payment ∧ A.H=B.H) ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
        ¬onPanel ((Z.exceptionPassive++M.assisted)++Z.restLabels) e →
        e∈(debitForest Z.hostGraph (Z.internalDebits++B.payment)).edges) ∧
      (∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++B.payment) Z.restLabels x).length≤
        Z.restLabels.length/10+coreBudget n R) ∧ D₀⊆B.payment ∧
      ∃ A : Z.AuxPrefixBook M B D₀,∀ L,plan=.some L →
        (∀ y,forestLoad A.tips y≤L.threshold+L.bump) ∧
        mass A.tips Prod.snd≤M.assisted.length*L.maxSize ∧
        (∀ y∈Z.restLabels,(targetsInto (Z.internalDebits++B.payment) M.assisted y).length≤U.length/10000000000+1) ∧
        LargeStock.AssistedDebt A.donors U.length p M.assisted.length ∧
        DegreeForecast A.degrees Z.restLabels.length (coreBudget n R) M.assisted.length := by
  have physical (e : Edge (m+1+p)) (geo : onPanel (U++Z.exceptionPassive) e) :
      e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges :=
    mem_debitForest.mpr ⟨Edge.mem_complete e,fun h => panelFresh e h geo⟩
  by_cases empty : M.assisted=[]
  · have fresh : ∀ e∈Z.internalDebits++E,¬onPanel Z.exceptionPassive e := by
      intro e em h
      exact panelFresh e em ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩
    obtain ⟨r⟩ := Z.native_passive_clique_rows
    have ce : ∀ e,e∈(cutZone Z.exceptionPassive M.assisted).edges ↔
        e∈(cliqueZone Z.exceptionPassive).edges := by
      intro e
      rw [empty,cutZone,List.append_nil,mem_debitForest]
      exact ⟨And.left,fun eP => ⟨eP,fun hz => by
        have bad := (clique_iff_onPanel.mp hz).1
        simp at bad⟩⟩
    refine ⟨⟨E,prior,cliqueZone Z.exceptionPassive,r,?_,fun e h _ => physical e h,?_⟩,
      .inl ⟨empty,rfl⟩,(fun _ em _ => em),?_,(fun _ hm => edges.mem_iff.mpr hm),
      ⟨[],⟨[],[],[]⟩,[],.inl ⟨empty,rfl,edges,rfl,rfl⟩⟩,fun _ _ =>
        ⟨fun _ => Nat.zero_le _,Nat.zero_le _,?_,by change LargeStock.AssistedDebt (⟨[],[],[]⟩ : ExceptionalSelected.DonorMeters (m+1+p)) U.length p M.assisted.length; rw [empty]; exact LargeStock.AssistedDebt.empty _ _,
          by change DegreeForecast ([] : List (Fin (m+1+p)×Nat)) Z.restLabels.length (coreBudget n R) M.assisted.length
             rw [empty]; exact DegreeForecast.empty _ _⟩⟩
    · intro e
      rw [ce]
      exact ⟨fun em => ⟨em,mem_debitForest.mpr ⟨Edge.mem_complete e,
        fun hm => fresh e hm (clique_iff_onPanel.mp em)⟩⟩,And.left⟩
    · intro e he
      have geo := clique_iff_onPanel.mp he
      exact ⟨List.mem_append_right _ geo.1,List.mem_append_right _ geo.2⟩
    · have nd : U.Nodup := (List.nodup_append.mp
        ((List.nodup_append.mp Z.exception_separate).1.sublist (peel.remain_sublist_native.append_right _))).1
      obtain ⟨_,_,_,_,_,small,_⟩ := Z.small_concrete_rates peel.remain nd sc thin passiveSmall
      obtain ⟨init,ignored,perm,_,_,off,_,deg⟩ := Z.peeled_projected_stock peel prior edges small
      intro x xm
      have none := targets_into_empty ignored Z.restLabels x xm (fun e hm h =>
        off e hm ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩)
      have measure := (targets_into_perm perm Z.restLabels x).length_eq
      conv at measure => rhs; rw [target_into_append,none,List.nil_append]
      change (targetsInto (Z.internalDebits++E) Z.restLabels x).length≤_
      rw [measure]
      have d := deg x
      omega
    · intro y _
      change (targetsInto (Z.internalDebits++E) M.assisted y).length≤_
      rw [empty]
      have nil : targetsInto (Z.internalDebits++E) [] y=[] := by
        apply List.filter_eq_nil_iff.mpr
        simp
      rw [nil,List.length_nil]
      exact Nat.zero_le _
  · obtain ⟨A,threshold,orig,invoice,keeps,limit⟩ :=
      Z.native_large_assisted_scaled_booked peel prior edges M plan empty sc ok thin passiveSmall
    have realBill : A.last.prev.Perm (D₀++(A.executed.placedCore++A.last.cut.physical.paid)) :=
      invoice.trans (edges.append_right _)
    refine ⟨⟨A.last.prev,A.last.old,A.H,A.rows,?_,?_,A.ends⟩,.inr ⟨A,rfl,rfl⟩,?_,?_,
      (fun _ h => realBill.mem_iff.mpr (List.mem_append_left _ h)),
      ⟨A.executed.tipBill,A.executed.donorBook,A.executed.degreeBook,.inr ⟨A,rfl,rfl,orig,rfl,rfl,rfl,realBill⟩⟩,?_⟩
    · intro e
      constructor
      · intro em
        have zone := (mem_debitForest.mp (A.residue ▸ em)).1
        exact ⟨zone,A.available em⟩
      · rintro ⟨zone,fresh⟩
        rw [A.residue]
        apply mem_debitForest.mpr
        refine ⟨zone,fun paid => (mem_debitForest.mp fresh).2 ?_⟩
        exact A.last.named.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ paid))
    · intro e geo off
      apply keeps e (physical e geo) _ off
      rintro ⟨_, touching⟩
      have original : (U++Z.exceptionPassive)⊆Z.exceptionalLabels := fun e h =>
        (List.mem_append.mp h).elim (fun u => List.mem_append_left _ (peel.remain u)) (List.mem_append_right _)
      exact touching.elim
        (fun h => (List.nodup_append.mp Z.exception_separate).2.2 _ (original geo.1) _ h rfl)
        (fun h => (List.nodup_append.mp Z.exception_separate).2.2 _ (original geo.2) _ h rfl)

    · intro e em off
      refine keeps e em (fun wrong => off wrong.1) ?_
      intro on
      have ends := clique_iff_onPanel.mp (mem_debitForest.mp on).1
      exact off ⟨List.mem_append_left _ ends.1,List.mem_append_left _ ends.2⟩
    · intro x xm
      have transfer := A.last.donor_rate_world Z A.rates x xm
      rwa [threshold] at transfer
    · intro L eq
      obtain ⟨tip,due,contact,donors,degrees⟩ := limit L eq
      refine ⟨tip,due,?_,donors,degrees⟩
      intro y yw
      have skip : targetsInto A.last.ignored M.assisted y=[] := by
        apply cross_targets_empty _ Z.restLabels _ _ yw
        rintro e em ⟨⟨x,xw,xe⟩,⟨z,zc,ze⟩⟩
        have W : x∈(Z.exceptionPassive++M.assisted)++Z.restLabels := List.mem_append_right _ xw
        have C : z∈(Z.exceptionPassive++M.assisted)++Z.restLabels :=
          List.mem_append_left _ (List.mem_append_right _ zc)
        by_cases l : x=e.low
        · have r : z=e.high := ze.resolve_left (fun h => by
            have x0 : z∈Z.restLabels := h.trans l.symm ▸ xw
            exact A.rates.outsideW z x0 (List.mem_append_right _ zc))
          exact A.last.ignoredOff e em ⟨l ▸ W,r ▸ C⟩
        · have r := xe.resolve_left l
          have s : z=e.low := ze.resolve_right (fun h => by
            have x0 : z∈Z.restLabels := h.trans r.symm ▸ xw
            exact A.rates.outsideW z x0 (List.mem_append_right _ zc))
          exact A.last.ignoredOff e em ⟨s ▸ C,r ▸ W⟩
      have cut : targetsInto A.last.cut.physical.paid M.assisted y=[] := by
        apply cross_targets_empty _ Z.restLabels _ _ yw
        rintro e em ⟨⟨x,xw,xe⟩,_⟩
        have scope := clique_iff_onPanel.mp (mem_debitForest.mp (A.last.cut.physical.physical em)).1
        exact A.rates.outsideW x xw (xe.elim (fun eq => eq ▸ scope.1) (fun eq => eq ▸ scope.2))
      have out := (targets_into_perm A.last.named M.assisted y).length_eq
      conv at out => rhs; rw [target_into_append,skip,List.nil_append,target_into_append,cut,List.append_nil]
      rw [out]
      exact contact y yw

theorem native_auxiliary_prefix_bounded_with_peel {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (panelFresh : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ B : Z.AuxPrefix M,
      ((M.assisted=[] ∧ B.payment=E) ∨
      ∃ A : Z.LargePanelReceipt M,A.last.prev=B.payment ∧ A.H=B.H) ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
        ¬onPanel ((Z.exceptionPassive++M.assisted)++Z.restLabels) e →
        e∈(debitForest Z.hostGraph (Z.internalDebits++B.payment)).edges) ∧
      (∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++B.payment) Z.restLabels x).length≤
        Z.restLabels.length/10+coreBudget n R) ∧ D₀⊆B.payment := by
  obtain ⟨B,h,k,rate,included,_,_⟩ := Z.native_auxiliary_prefix_with_book M peel prior edges panelFresh none sc ok thin passiveSmall
  exact ⟨B,h,k,rate,included⟩

theorem native_auxiliary_prefix_bounded {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (panelFresh : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ B : Z.AuxPrefix M,
      ((M.assisted=[] ∧ B.payment=E) ∨
      ∃ A : Z.LargePanelReceipt M,A.last.prev=B.payment ∧ A.H=B.H) ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
        ¬onPanel ((Z.exceptionPassive++M.assisted)++Z.restLabels) e →
        e∈(debitForest Z.hostGraph (Z.internalDebits++B.payment)).edges) ∧
      (∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++B.payment) Z.restLabels x).length≤
        Z.restLabels.length/10+coreBudget n R) := by
  obtain ⟨B,k,l,r,_⟩ := Z.native_auxiliary_prefix_bounded_with_peel M peel prior edges panelFresh sc ok thin passiveSmall
  exact ⟨B,k,l,r⟩

theorem native_auxiliary_prefix_full {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (panelFresh : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ B : Z.AuxPrefix M,
      ((M.assisted=[] ∧ B.payment=E) ∨
      ∃ A : Z.LargePanelReceipt M,A.last.prev=B.payment ∧ A.H=B.H) ∧
      (∀ e∈(debitForest Z.hostGraph (Z.internalDebits++E)).edges,
        ¬onPanel ((Z.exceptionPassive++M.assisted)++Z.restLabels) e →
        e∈(debitForest Z.hostGraph (Z.internalDebits++B.payment)).edges) := by
  obtain ⟨B,k,l,_⟩ := Z.native_auxiliary_prefix_bounded M peel prior edges panelFresh sc ok thin passiveSmall
  exact ⟨B,k,l⟩

theorem native_auxiliary_prefix_recorded {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (panelFresh : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    ∃ B : Z.AuxPrefix M,
      (M.assisted=[] ∧ B.payment=E) ∨
      ∃ A : Z.LargePanelReceipt M,A.last.prev=B.payment ∧ A.H=B.H := by
  obtain ⟨B,h,_⟩ := Z.native_auxiliary_prefix_full M peel prior edges panelFresh sc ok thin passiveSmall
  exact ⟨B,h⟩

theorem native_auxiliary_prefix {D₀ E : List (Edge (m+1+p))}
    (peel : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive U D₀)
    (prior : Z.EarlyRun Z.hostGraph Z.internalDebits E) (edges : E.Perm D₀)
    (panelFresh : ∀ e∈Z.internalDebits++E,¬onPanel (U++Z.exceptionPassive) e)
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β)
    (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    Nonempty (Z.AuxPrefix M) := by
  obtain ⟨B,_⟩ := Z.native_auxiliary_prefix_recorded M peel prior edges panelFresh sc ok thin passiveSmall
  exact ⟨B⟩

end BHPT.SmallCore.Regular.Layout
