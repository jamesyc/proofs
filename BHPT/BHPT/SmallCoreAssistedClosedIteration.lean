module
public import BHPT.SmallCoreAssistedClosedBook

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner

/-- Fixed numeric instance for the small remainder. All hypotheses
refer to scalar constants and inherited physical palettes, not
future embeddings or future row identities. -/
structure IterationParameters (Q W : List (Fin w)) (q n b d : Nat) where
  Qlen : Q.length=q
  Qnd : Q.Nodup
  Wnd : W.Nodup
  separated : ∀ x∈W,x∉Q
  groups : 9*d≤q
  large : 2000000≤q
  nPos : 0<n
  startEdges : Nat
  startMass : Nat
  startQW : Nat
  donorThreshold : Nat
  donorPos : 0<donorThreshold
  donorBanCap : Nat
  panelDegree : Nat
  massRate : 2000000000*(n*startMass+d*(100*b*(3000000*q)))≤n*(q*q)
  donorRate : 2*(startEdges+d*b)≤donorThreshold*donorBanCap
  panelRate : n*startQW+100*b*((10^10+1)*q)≤n*panelDegree
  Wroom : 1+donorBanCap+q/1000+b+2+max (donorThreshold+b) panelDegree+2*panelDegree≤W.length

variable {F : Fin w→Tree} {Q W : List (Fin w)} {q n b K d : Nat}

abbrev roundArcs (L : List (ClosedGuest F q K n b)) := L.map ClosedGuest.guards

structure IterationStock (M : IterationParameters Q W q n b d)
    (pending : List (ClosedGuest F q K n b)) (r : Nat) where
  ledger : ClosedLedger Q (roundArcs pending) q r
  booked : List (Fin w×Nat)
  stepCount : r+pending.length=d
  bookingMass : mass booked Prod.snd≤r*(3000000*q)
  bookingPeak : ∀ x,forestLoad (booked++ClosedGuest.waitingBill pending) x≤(10^10+1)*q
  edgeCount : ledger.core.length≤M.startEdges+r*b
  contactMass : n*mass ledger.core (qCost Q)≤n*M.startMass+r*(100*b*(3000000*q))
  panelDegree : ∀ x∈Q,n*(targetsInto ledger.core W x).length≤n*M.startQW+100*b*forestLoad booked x
  donorDegree : ∀ x∈W,(targetsInto ledger.core W x).length≤M.donorThreshold+b
  donorPanel : ∀ x∈W,(targetsInto ledger.core Q x).length≤2*(q/1000000)

namespace IterationStock

variable (M : IterationParameters Q W q n b d)

def start (L : List (ClosedGuest F q K n b)) (count : L.length=d)
    (early : List (Edge w)) (nd : early.Nodup) (safe : ∀ e∈early,e∉(cliqueZone Q).edges)
    (guardDistinct : (pairHeads (roundArcs L)).Nodup)
    (earlySize : early.length≤M.startEdges) (earlyMass : mass early (qCost Q)≤M.startMass)
    (earlyQ : ∀ x∈Q,(targetsInto early W x).length≤M.startQW)
    (earlyW : ∀ x∈W,(targetsInto early W x).length≤M.donorThreshold+b)
    (earlyDonor : ∀ x∈W,(targetsInto early Q x).length≤2*(q/1000000)) :
    IterationStock M L 0 where
  ledger := ClosedLedger.start Q (roundArcs L) q early nd safe
  booked := []
  stepCount := by simpa using count
  bookingMass := by simp [mass]
  bookingPeak := fun x => Nat.le_trans (ClosedGuest.waiting_bill_peak L guardDistinct x) (by omega)
  edgeCount := by simpa [ClosedLedger.start] using earlySize
  contactMass := by simpa [ClosedLedger.start] using Nat.mul_le_mul_left n earlyMass
  panelDegree := by
    intro x hx
    simpa [ClosedLedger.start,forestLoad,mass] using Nat.mul_le_mul_left n (earlyQ x hx)
  donorDegree := earlyW
  donorPanel := earlyDonor

private theorem prior_q_cap {pending : List (ClosedGuest F q K n b)} {r : Nat}
    (Z : IterationStock M pending r) (x : Fin w) (h : x∈Q) :
    (targetsInto Z.ledger.core W x).length≤M.panelDegree := by
  have wt := Z.bookingPeak x
  unfold forestLoad at wt
  rw [mass_append_exact] at wt
  have wt' : forestLoad Z.booked x≤(10^10+1)*q := by unfold forestLoad; omega
  have h₁ := Nat.add_le_add_left (Nat.mul_le_mul_left (100*b) wt') (n*M.startQW)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_trans (Z.panelDegree x h) h₁) M.panelRate) M.nPos

private theorem sourceCount (g : ClosedGuest F q K n b) (small : (F g.id).coreLabels.length≤b) :
    (finalLive g.source.fixed g.source.steps).length≤b :=
  Nat.le_trans (g.source.live_distinct.length_le_of_subset (fun u h => (g.source.core_live u).mp h)) small

/-- Physical one-step recurrence: all Q and W contact hypotheses are
computed from the actual already paid edges. Each new charge is
transported through the original embedding and retained in the updated
stock; downstream users receive the exact original leaf ticket receipt. -/
theorem step_masked {g : ClosedGuest F q K n b} {rest : List (ClosedGuest F q K n b)} {r : Nat}
    (Z : IterationStock M (g::rest) r) (Klarge : 3000000000000≤K)
    (distinct : (pairHeads (roundArcs (g::rest))).Nodup)
    (inside : pairHeads (roundArcs (g::rest))⊆Q)
    (X : List (Fin w))
    (extraRoom : 1+M.donorBanCap+X.length+q/1000+b+2+
      max (M.donorThreshold+b) M.panelDegree+2*M.panelDegree≤W.length)
    (small : (F g.id).coreLabels.length≤b) (coreSmall : (F g.id).coreGraph.edges.length≤b) :
    ∃ A : g.source.StepReceipt W Z.ledger,∃ next : IterationStock M rest (r+1),
      next.ledger=A.next ∧ next.booked=Z.booked++g.source.weightBill A.embedding ∧
      (∀ u∈donorSites g.source.steps,A.embedding.image u∉X) := by
  let U := g.source
  let ledger := Z.ledger
  let book := Z.booked++ClosedGuest.waitingBill (g::rest)
  let WB := busyForest (incidenceRows ledger.core W) M.donorThreshold
  have rCap : r≤d := by have h := Z.stepCount; omega
  have bm₁ := Z.bookingMass
  have bm₂ := ClosedGuest.waiting_bill_mass (g::rest)
  have bookBound : mass book Prod.snd≤3000000*q*d := by
    unfold book
    rw [mass_append_exact]
    have h := Nat.add_le_add bm₁ bm₂
    rwa [←Nat.add_mul,Z.stepCount,Nat.mul_comm] at h
  have contactBudget : 2000000000*mass ledger.core (qCost Q)≤q*q := by
    have rLe := Nat.mul_le_mul_right (100*b*(3000000*q)) rCap
    have before := Nat.le_trans Z.contactMass (Nat.add_le_add_left rLe (n*M.startMass))
    have above := Nat.le_trans (Nat.mul_le_mul_left 2000000000 before) M.massRate
    have id : 2000000000*(n*mass ledger.core (qCost Q))=
        n*(2000000000*mass ledger.core (qCost Q)) := by ac_rfl
    rw [id] at above
    exact Nat.le_of_mul_le_mul_left above M.nPos
  have WBbound : WB.length≤M.donorBanCap := by
    have debit := donor_busy_true ledger.core W M.donorThreshold
    change M.donorThreshold*WB.length≤mass ledger.core (qCost W) at debit
    have cost : mass ledger.core (qCost W)≤2*ledger.core.length := by
      have h := DegreeLedger.sum_map_le ledger.core (qCost W) (fun _ => 2) (fun e _ => by
        by_cases a : e.low∈W <;> by_cases c : e.high∈W <;> simp [qCost,a,c])
      change mass ledger.core (qCost W)≤mass ledger.core (fun _ => 2) at h
      rwa [mass_const] at h
    have upto := Nat.le_trans Z.edgeCount (Nat.add_le_add_left (Nat.mul_le_mul_right b rCap) M.startEdges)
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans debit (Nat.le_trans cost (Nat.le_trans (Nat.mul_le_mul_left 2 upto) M.donorRate))) M.donorPos
  have listBound : U.steps.length≤b := by
    have h := sourceCount g small
    unfold finalLive at h
    simp only [List.length_append,List.length_map,List.length_reverse] at h
    exact Nat.le_trans (Nat.le_add_right _ _) h
  have rooms : 1+(WB++X).length+q/1000+U.steps.length+2+max (M.donorThreshold+b) M.panelDegree+
      2*M.panelDegree≤W.length := by rw [List.length_append]; omega
  have gx : g.guards.1∈Q ∧ g.guards.2∈Q := by
    exact ⟨inside (List.mem_cons_self),inside (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  have toW (y : Fin w) (hy : y∈W) :
      (targetsInto ledger.core W y).length≤max (M.donorThreshold+b) M.panelDegree :=
    Nat.le_trans (Z.donorDegree y hy) (Nat.le_max_left _ _)
  have toW' (y : Fin w) (hy : y∈Q) :
      (targetsInto ledger.core W y).length≤max (M.donorThreshold+b) M.panelDegree :=
    Nat.le_trans (prior_q_cap M Z y hy) (Nat.le_max_right _ _)
  obtain ⟨A,centerGood,donorGood⟩ := U.actual_closed_step_booked ledger M.Qlen M.Qnd M.Wnd
    M.separated distinct inside (Nat.le_of_eq (by simpa [roundArcs] using Z.stepCount)) M.groups M.large
    Klarge book bookBound (WB++X) _ _ rooms Z.donorPanel contactBudget toW toW'
    (prior_q_cap M Z _ gx.1) (prior_q_cap M Z _ gx.2)
  let f := A.embedding
  let B := U.weightBill f
  let realCore := f.payment (fun _ => true)
  have xg₀ : f.image U.g₀∈Q := A.guardLeft.symm ▸ gx.1
  have xg₁ : f.image U.g₁∈Q := A.guardRight.symm ▸ gx.2
  have newCost := U.debit_panel_mass f M.Qnd xg₀ xg₁ A.centerLocations A.donorLocations M.separated
  have newLen : realCore.length≤b := by
    rw [PartialEmbedding.payment_length]
    change (((F g.id).graph.induce (finalLive U.fixed U.steps)).edges.filter _).length≤b
    rw [U.core_graph_exact]
    exact Nat.le_trans (List.length_filter_le _ _) coreSmall
  have oldFit : ((finalLive U.fixed U.steps).map f.image |>.filter (fun x => decide (x∈W))).length≤b :=
    Nat.le_trans (List.length_filter_le _ _) (by simpa using sourceCount g small)
  have skip (u : Fin (F g.id).order) (h : u∈finalLive U.fixed U.steps)
      (liveW : f.image u∈W) : f.image u∉WB := by
    rcases U.center_or_donor u h with same|same
    · subst u; exact False.elim (M.separated _ liveW xg₀)
    · rcases same with same|same
      · subst u; exact False.elim (M.separated _ liveW xg₁)
      · rcases same with same|same
        · exact False.elim (M.separated _ liveW (A.centerLocations u same))
        · exact fun hm => donorGood u same (List.mem_append_left _ hm)
  let next : IterationStock M rest (r+1) := {
    ledger := A.next
    booked := Z.booked++B
    stepCount := by have h := Z.stepCount; simp only [List.length_cons] at h; omega
    bookingMass := by
      rw [mass_append_exact,Nat.succ_mul]
      exact Nat.add_le_add Z.bookingMass (U.weight_bill_mass f)
    bookingPeak := g.replace_guard_book f A.guardLeft A.guardRight Z.booked rest Z.bookingPeak centerGood
    edgeCount := by
      rw [A.addCore,List.length_append,Nat.succ_mul]
      have h := Z.edgeCount
      change Z.ledger.core.length+realCore.length≤M.startEdges+(r*b+b)
      omega
    contactMass := by
      rw [A.addCore,mass_append_exact,Nat.mul_add,Nat.succ_mul]
      have h := Nat.add_le_add Z.contactMass newCost
      exact Nat.le_trans h (by omega)
    panelDegree := by
      intro x hx
      rw [A.addCore,target_into_append,List.length_append,Nat.mul_add]
      change _≤n*M.startQW+100*b*mass (Z.booked++B) _
      rw [mass_append_exact,Nat.mul_add]
      have t : (targetsInto realCore W x).length≤(debitTargets realCore x).length :=
        List.length_filter_le _ _
      have cost := U.debit_panel_site f xg₀ xg₁ A.centerLocations A.donorLocations M.separated x hx
      have fwd := Nat.le_trans (Nat.mul_le_mul_left _ t) cost
      have prev := Z.panelDegree x hx
      change n*(targetsInto ledger.core W x).length≤n*M.startQW+100*b*mass Z.booked _ at prev
      change n*(targetsInto realCore W x).length≤100*b*mass B _ at fwd
      exact Nat.le_trans (Nat.add_le_add prev fwd) (by omega)
    donorDegree := by
      intro x hx
      rw [A.addCore]
      exact replay_paid_donor_caps ledger.core f (fun _ => true) W W M.donorThreshold b
        Z.donorDegree skip oldFit x hx
    donorPanel := A.donorCap
  }
  exact ⟨A,next,rfl,rfl,fun u hu hm => donorGood u hu (List.mem_append_right _ hm)⟩

theorem step {g : ClosedGuest F q K n b} {rest : List (ClosedGuest F q K n b)} {r : Nat}
    (Z : IterationStock M (g::rest) r) (Klarge : 3000000000000≤K)
    (distinct : (pairHeads (roundArcs (g::rest))).Nodup)
    (inside : pairHeads (roundArcs (g::rest))⊆Q)
    (small : (F g.id).coreLabels.length≤b) (coreSmall : (F g.id).coreGraph.edges.length≤b) :
    ∃ A : g.source.StepReceipt W Z.ledger,∃ next : IterationStock M rest (r+1),
      next.ledger=A.next ∧ next.booked=Z.booked++g.source.weightBill A.embedding := by
  have room := M.Wroom
  obtain ⟨A,next,h,g,_⟩ := step_masked M Z Klarge distinct inside [] (by simpa using room) small coreSmall
  exact ⟨A,next,h,g⟩

end IterationStock
end BHPT.SmallCore.Assisted
