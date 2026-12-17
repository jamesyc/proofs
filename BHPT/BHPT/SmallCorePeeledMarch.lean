module
public import BHPT.SmallCorePeeledRoster
public import BHPT.SmallCorePeeledDatedJob
public import BHPT.SmallCoreExceptionalFrameCharges

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted DiffuseOwner ClosedTransfers
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

structure PeelRates where
  coreCap : Nat
  leafCap : Nat
  degreeThreshold : Nat
  leafThreshold : Nat
  degreeAllowance : Nat
  leafAllowance : Nat
  positiveDegree : 0<degreeThreshold
  positiveLeaf : 0<leafThreshold
  room : 1+coreCap+degreeAllowance+leafAllowance+(degreeThreshold+(coreCap+1))≤Z.restLabels.length

variable (P : Z.PeelRates)
variable {L U : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))}

structure PeelMeter (todo : List (Fin (m+1+p))) (E : List (Edge (m+1+p))) (bill : List (Fin (m+1+p)×Nat)) where
  real : Z.EarlyRun Z.hostGraph Z.internalDebits E
  available : ∀ x∈todo,∀ y∈Z.restLabels,(debitForest Z.hostGraph (Z.internalDebits++E)).Adj x y
  degree : ∀ x∈Z.restLabels,(targetsInto (Z.internalDebits++E) Z.restLabels x).length≤
    P.degreeThreshold+(P.coreCap+1)
  load : ∀ x,forestLoad bill x≤P.leafThreshold+P.leafCap/2
  degreeBudget : mass (Z.internalDebits++E) (qCost Z.restLabels)+todo.length*(2*(P.coreCap+1))≤
    P.degreeThreshold*P.degreeAllowance
  leafBudget : mass bill Prod.snd+todo.length*P.leafCap≤P.leafThreshold*P.leafAllowance

structure PeeledResult (todo : List (Fin (m+1+p))) (E S₀ : List (Edge (m+1+p)))
    (before : List (Fin (m+1+p)×Nat)) where
  frames : List (OriginalFrame Z.exceptionalFamily)
  ids : frames.map Sigma.fst=todo
  added : List (Edge (m+1+p))
  after : List (Fin (m+1+p)×Nat)
  meter : Z.PeelMeter P [] (E++added) after
  old : (S₀++added).Perm (frames.flatMap ClosedTransfers.bill)
  addedOuter : ∀ e∈added,¬onPanel Z.exceptionalLabels e
  frameSites : ∀ f∈frames,f.2.frameSite Z.outerLabels
  onlyOwner : ∀ f∈frames,∀ u∈f.2.pending,
    f.2.placed.image (f.2.parent u)∉Z.restLabels→f.2.placed.image (f.2.parent u)=f.1
  waits : ∀ y∈Z.restLabels,
    mass frames (fun f => f.2.waitAt y)+forestLoad before y≤forestLoad after y

set_option maxHeartbeats 800000 in
/-- The peeled donor-only recursion keeps the actual old stars and
adds only new donor cores. Both absolute donor thresholds are tested
at every date, and both total budgets charge all outstanding guests
before the choice, not after it. -/
theorem march_peeled (S : PeelRun Z.exceptionalFamily Z.exceptionPassive L U S₀)
    (largest : S.Largest) (Lnd : (L++Z.exceptionPassive).Nodup)
    (inside : L⊆Z.exceptionActive)
    (sizes : ∀ x∈L,2≤(Z.exceptionalFamily x).size ∧ (Z.exceptionalFamily x).size≤P.leafCap ∧
      (Z.exceptionalFamily x).coreLabels.length≤P.coreCap ∧ (Z.exceptionalFamily x).coreGraph.edges.length≤P.coreCap)
    (bill : List (Fin (m+1+p)×Nat)) (meter : Z.PeelMeter P S.removed E bill) :
    Nonempty (Z.PeeledResult P S.removed E S₀ bill) := by
  induction S generalizing E bill with
  | stop closed =>
    refine ⟨⟨[],rfl,[],bill,?_,by simp,by simp,by simp,by simp,fun _ _ => by simp [mass]⟩⟩
    simpa only [List.append_nil,PeelRun.removed] using meter
  | @remove L U D₀ x xx star enough tail ih =>
    let W := Z.restLabels
    let used := Z.internalDebits++E
    let b := P.coreCap
    let A := busyForest (incidenceRows used W) P.degreeThreshold
    let B := busyForest bill P.leafThreshold
    let allowed := A++B
    let loss := P.degreeThreshold+(b+1)
    have past : Z.PeelMeter P (x::tail.removed) E bill := meter
    have wa : A.length≤P.degreeAllowance := by
      have h := donor_busy_true used W P.degreeThreshold
      have hold := past.degreeBudget
      change P.degreeThreshold*A.length≤mass used (qCost W) at h
      change mass used (qCost W)+(x::tail.removed).length*(2*(b+1))≤_ at hold
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans h (by omega)) P.positiveDegree
    have wb : B.length≤P.leafAllowance := by
      have h := busyForest_count bill P.leafThreshold
      have hold := past.leafBudget
      change P.leafThreshold*B.length≤mass bill Prod.snd at h
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans h (by omega)) P.positiveLeaf
    have fit : 1+b+allowed.length+loss≤W.length := by
      have room := P.room
      change 1+b+P.degreeAllowance+P.leafAllowance+loss≤W.length at room
      simp only [allowed,List.length_append]
      omega
    have Wnd := (List.nodup_append.mp Z.exception_separate).2.1
    have xs : x∈Z.exceptionActive := inside xx
    have xw : x∉W := fun h => (List.nodup_append.mp Z.exception_separate).2.2 x (List.mem_append_left _ xs) x h rfl
    have owners : (L.erase x++Z.exceptionPassive)⊆Z.exceptionalLabels := fun u h =>
      (List.mem_append.mp h).elim (fun h => List.mem_append_left _ (inside (List.erase_subset h))) (List.mem_append_right _)
    have noOwner : x∉L.erase x++Z.exceptionPassive := fun h => (List.mem_append.mp h).elim
      ((List.nodup_append.mp Lnd).1.not_mem_erase) (fun h => (List.nodup_append.mp Lnd).2.2 x xx x h rfl)
    have layout := sizes x xx
    obtain ⟨R⟩ := pay_peeled_dated star used W allowed b loss Wnd
      (Lnd.sublist (List.erase_sublist.append_right _)) layout.2.2.1 xw noOwner
      (fun y yw yh => (List.nodup_append.mp Z.exception_separate).2.2 y (owners yh) y yw rfl)
      (past.available x List.mem_cons_self) past.degree fit
    let fresh := R.core.payment (fun _ => true)
    let next := E++fresh
    let cost := tipCharge R.core W
    have whereAt (u) (um : u∈peelCoreList (Z.exceptionalFamily x) star.root) :
        R.core.image u∈Z.outerLabels := by
      rcases List.mem_append.mp um with h|h
      · exact List.mem_append_right _ (R.placed u h).1
      · rw [List.mem_singleton.mp h,R.root]
        exact List.mem_append_left _ (List.mem_append_left _ xs)
    have owned (e) (hm : e∈fresh) : ¬onPanel Z.exceptionalLabels e := fun on =>
      (R.coreSupport e hm).2.elim
        (fun h => (List.nodup_append.mp Z.exception_separate).2.2 _ on.1 _ h rfl)
        (fun h => (List.nodup_append.mp Z.exception_separate).2.2 _ on.2 _ h rfl)
    have low (u) (um : u∈(Z.exceptionalFamily x).coreLabels) (uw : R.core.image u∈W) :
        tipCount (Z.exceptionalFamily x) u≤P.leafCap/2 := by
      have ne : u≠star.root := fun q => xw (R.root ▸ (q ▸ uw))
      have biggest := largest.1
      have h := secondary_at_most_half _ layout.1 star.root biggest ne
      exact (Nat.le_div_iff_mul_le (by decide)).mpr
        (by rw [Nat.mul_comm]; exact Nat.le_trans h layout.2.1)
    have avoid (u) (h : u∈peelCoreList (Z.exceptionalFamily x) star.root)
        (uw : R.core.image u∈W) : R.core.image u∉allowed := by
      rcases List.mem_append.mp h with j|j
      · exact (R.placed u j).2
      · rw [List.mem_singleton.mp j,R.root] at uw
        exact False.elim (xw uw)
    have newload := tipCharge_advance R.core W bill P.leafThreshold (P.leafCap/2)
      (peel_core_covers _ _) past.load low (fun u h uw bad =>
        avoid u (peel_core_covers _ _ h) uw (List.mem_append_right _ bad))
    have len : fresh.length≤b+1 := Nat.le_trans R.coreCount (Nat.add_le_add_right layout.2.2.2 1)
    have degreeAdded : mass fresh (qCost W)≤2*(b+1) := by
      have h := DegreeLedger.sum_map_le fresh (qCost W) (fun _ => 2) (fun e _ => by
        by_cases l : e.low∈W <;> by_cases r : e.high∈W <;> simp [qCost,l,r])
      change mass fresh (qCost W)≤mass fresh (fun _ => 2) at h
      rw [mass_const] at h
      exact Nat.le_trans h (Nat.mul_le_mul_left _ len)
    have budget_step {a c z k t : Nat} (bound : c≤k) (all : a+(z+1)*k≤t) :
        a+c+z*k≤t := by
      rw [Nat.add_mul] at all
      simp only [Nat.one_mul] at all
      omega
    have budget_tips {a c z k t : Nat} (bound : c≤k) (all : a+(z+1)*k≤t) :
        c+a+z*k≤t := by
      rw [Nat.add_comm c a]
      exact budget_step bound all
    have stock : Z.PeelMeter P tail.removed next (cost++bill) := {
      real := .add _ past.real _ _ R.core _ (.outer whereAt)
      available := by
        intro u um v vm
        have un := (List.nodup_append.mp Lnd).1
        have uq : u∈L.erase x := tail.removed_original um
        have ne := (un.mem_erase_iff.mp uq).1
        have before := past.available u (List.mem_cons_of_mem _ um) v vm
        have uw : u∉W := fun h => (List.nodup_append.mp Z.exception_separate).2.2 u
          (List.mem_append_left _ (inside (List.erase_subset uq))) u h rfl
        obtain ⟨e,eh,ends⟩ := before
        refine ⟨e,mem_debitForest.mpr ⟨(mem_debitForest.mp eh).1,?_⟩,ends⟩
        intro spent
        have hit : e∈used++fresh := by simpa only [next,used,List.append_assoc] using spent
        rcases List.mem_append.mp hit with earlier|now
        · exact (mem_debitForest.mp eh).2 earlier
        · have shape := (R.coreSupport e now).1
          have choice : u∈x::W := ends.elim (fun a => a.1 ▸ shape.1) (fun a => a.1 ▸ shape.2)
          exact (List.mem_cons.mp choice).elim ne uw
      degree := by
        change ∀ q∈W,(targetsInto (Z.internalDebits++(E++fresh)) W q).length≤P.degreeThreshold+(b+1)
        rw [←List.append_assoc]
        apply replay_paid_donor_caps used R.core (fun _ => true) W W P.degreeThreshold (b+1) past.degree
          (fun u h uw bad => avoid u h uw (List.mem_append_left _ bad))
        exact Nat.le_trans (List.length_filter_le _ _) (by
          rw [List.length_map,peelCoreList,List.length_append,List.length_singleton,
            (orderedForest_perm _ _ _).length_eq]
          exact Nat.add_le_add_right (Nat.le_trans List.length_erase_le layout.2.2.1) 1)
      load := newload
      degreeBudget := by
        change mass (Z.internalDebits++(E++fresh)) (qCost W)+tail.removed.length*(2*(b+1))≤_
        rw [←List.append_assoc,mass_append_exact]
        exact budget_step degreeAdded past.degreeBudget
      leafBudget := by
        change mass (cost++bill) Prod.snd+tail.removed.length*P.leafCap≤_
        rw [mass_append_exact]
        exact budget_tips (Nat.le_trans (tipCharge_mass R.core W layout.1) layout.2.1) past.leafBudget
    }
    obtain ⟨T⟩ := ih largest.2 (Lnd.sublist (List.erase_sublist.append_right _))
      (fun _ h => inside (List.erase_subset h)) (fun u h => sizes u (List.erase_subset h))
      (cost++bill) stock
    let current : OriginalFrame Z.exceptionalFamily := ⟨x,R.complete⟩
    refine ⟨⟨current::T.frames,by simp only [List.map_cons,T.ids,PeelRun.removed,current],
      fresh++T.added,T.after,?_,?_,?_,?_,?_,?_⟩⟩
    · simpa only [next,List.append_assoc] using T.meter
    · change (star.paid++D₀++(fresh++T.added)).Perm (ClosedTransfers.bill current++T.frames.flatMap ClosedTransfers.bill)
      have shift := (List.perm_append_comm (l₁:=star.paid) (l₂:=fresh)).append_right (D₀++T.added)
      have move := List.Perm.append_left star.paid ((List.perm_append_comm (l₁:=D₀) (l₂:=fresh)).append_right T.added)
      have paired := R.bills.append T.old
      have s₁ : (star.paid++D₀++(fresh++T.added)).Perm (star.paid++fresh++(D₀++T.added)) := by
        simpa only [List.append_assoc] using move
      have s₂ := s₁.trans shift
      exact s₂.trans paired
    · intro e em
      exact (List.mem_append.mp em).elim (owned e) (T.addedOuter e)

    · intro f fm
      rcases List.mem_cons.mp fm with rfl|fm
      · intro u um
        change R.complete.placed.image u∈Z.outerLabels
        rcases (R.liveExact u).mp um with live|paid
        · rw [R.stable u live]
          exact whereAt u live
        rw [R.exactOld u paid]
        have arrived : star.embed.image u∈(star.tips.map star.embed.image) := List.mem_map_of_mem paid
        rw [star.assignment] at arrived
        exact List.mem_append_left _ (owners arrived)
      exact T.frameSites f fm
    · intro f fm u um hw
      rcases List.mem_cons.mp fm with rfl|fm
      · let v := R.complete.parent u
        have core : v∈(Z.exceptionalFamily x).coreLabels :=
          R.complete.pending_parent_core layout.1
            (fun _ h => (R.liveExact _).mpr (.inl (peel_core_covers _ _ h))) um
        have live := peel_core_covers (Z.exceptionalFamily x) star.root core
        change R.complete.placed.image v∉W at hw
        change R.complete.placed.image v=x
        rw [R.stable v live]
        rcases List.mem_append.mp live with others|main
        · exact False.elim (hw ((R.stable v live).symm ▸ (R.placed v others).1))
        rw [List.mem_singleton.mp main,R.root]
      exact T.onlyOwner f fm u um hw
    · intro y yw
      have load := T.waits y yw
      have localBound : R.complete.waitAt y≤forestLoad cost y :=
        R.complete.waitAt_le_tipCharge R.core W layout.1
          (fun _ h => (R.liveExact _).mpr (.inl (peel_core_covers _ _ h)))
          (fun u h => R.stable u (peel_core_covers _ _ h)) yw
      have add : forestLoad (cost++bill) y=forestLoad cost y+forestLoad bill y :=
        mass_append_exact _ _ _
      rw [add] at load
      change R.complete.waitAt y+mass T.frames (fun f => f.2.waitAt y)+forestLoad bill y≤_
      omega

end BHPT.SmallCore.Regular.Layout
