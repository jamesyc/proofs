module
public import BHPT.SmallCoreAssistedClosedState

@[expose] public section

namespace BHPT.SmallCore.Assisted

private theorem bothHead (p : Fin w×Fin w) {L : List (Fin w×Fin w)} (h : p∈L) :
    p.1∈pairHeads L ∧ p.2∈pairHeads L :=
  ⟨List.mem_flatMap.mpr ⟨p,h,List.mem_cons_self⟩,
   List.mem_flatMap.mpr ⟨p,h,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

namespace ClosedSource
open DiffuseOwner
variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

theorem live_distinct : (finalLive U.fixed U.steps).Nodup := by
  unfold finalLive
  rw [List.map_reverse]
  refine List.nodup_append.mpr ⟨?_,?_,?_⟩
  obtain ⟨a,c,d⟩ := List.nodup_append.mp U.steps_nd
  · exact (List.reverse_perm _).nodup_iff.mpr c
  · exact (List.nodup_append.mp U.steps_nd).1
  · intro x hx y hy eq
    exact (List.nodup_append.mp U.steps_nd).2.2 y hy x (List.mem_reverse.mp hx) eq.symm

/-- Literal current guest and leaf embeddings, ordered accounts, and
the inherited two-millionth donor-contact cap for the next turn. -/
structure StepReceipt {Q : List (Fin w)} (W : List (Fin w))
    {a c : Fin w} {rest : List (Fin w×Fin w)} {r : Nat}
    (L : ClosedLedger Q ((a,c)::rest) q r) where
  embedding : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) L.core)
    (finalLive U.fixed U.steps)
  guardLeft : embedding.image U.g₀=a
  guardRight : embedding.image U.g₁=c
  centerLocations : ∀ u∈U.centers,embedding.image u∈Q
  donorLocations : ∀ u∈donorSites U.steps,embedding.image u∈W
  extra : List (Fin T.order)
  extended : PartialEmbedding T.graph (debitForest (Edge.graphComplete w) L.core)
    (finalLive U.fixed U.steps++extra)
  keeps : ∀ u∈finalLive U.fixed U.steps,extended.image u=embedding.image u
  added : DirectedSystem w
  original : PaidOriginal embedding added extra extended
  next : ClosedLedger Q rest q (r+1)
  addCore : next.core=L.core++embedding.payment (fun _ => true)
  addStar : next.star=L.star++added
  donorCap : ∀ x∈W,(targetsInto next.core Q x).length≤2*(q/1000000)

/-- Native transition mechanically computes the center bans from the
real remaining guards, used tails and original-weight history. The
donor-to-Q ban is computed from the *actual* old debit and is
re-certified for the next guest, not assumed for the new ledger.
Additional inherited W-stock (ordinary special placements) is a
separate prior measurement. -/
theorem actual_closed_step_booked {Q W : List (Fin w)} {a c : Fin w}
    {rest : List (Fin w×Fin w)} {r d : Nat} (L : ClosedLedger Q ((a,c)::rest) q r)
    (Qlen : Q.length=q) (Qnd : Q.Nodup) (Wnd : W.Nodup)
    (palette : ∀ x∈W,x∉Q)
    (guardND : (pairHeads ((a,c)::rest)).Nodup) (guardQ : pairHeads ((a,c)::rest)⊆Q)
    (count : r+(((a,c)::rest).length)≤d) (scale : 9*d≤q) (big : 2000000≤q)
    (Klarge : 3000000000000≤K)
    (priorBill : List (Fin w×Nat)) (billMass : mass priorBill Prod.snd≤3000000*q*d)
    (extraBan : List (Fin w))
    (dLoss fLoss : Nat)
    (Wroom : 1+extraBan.length+q/1000+U.steps.length+2+dLoss+2*fLoss≤W.length)
    (donorBound : ∀ x∈W,(targetsInto L.core Q x).length≤2*(q/1000000))
    (contactMass : 2000000000 * mass L.core
      (fun e => (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0))≤q*q)
    (toW : ∀ y∈W,(targetsInto L.core W y).length≤dLoss)
    (toW' : ∀ y∈Q,(targetsInto L.core W y).length≤dLoss)
    (leftW : (targetsInto L.core W a).length≤fLoss)
    (rightW : (targetsInto L.core W c).length≤fLoss) :
    ∃ A : U.StepReceipt W L,
      (∀ u∈U.centers,forestLoad priorBill (A.embedding.image u)<10^10*q) ∧
      (∀ u∈donorSites U.steps,A.embedding.image u∉extraBan) := by
  let all := (a,c)::rest
  let qt := q/1000000
  let BWeight := busyForest priorBill (10^10*q)
  let BOut := busyForest (tailBills L.star) (q/3)
  let qBan := (pairHeads all++BOut)++BWeight
  let BDonor := busyForest (incidenceRows L.core Q) qt
  let wBan := extraBan++BDonor
  let floor := (65*q+99)/100
  have bigK : 9*r≤q := by omega
  have hQ (p : Fin w×Fin w) (hp : p∈all) : p.1∈Q ∧ p.2∈Q :=
    ⟨guardQ (bothHead p hp).1,guardQ (bothHead p hp).2⟩
  have init : a∈Q ∧ c∈Q := hQ (a,c) List.mem_cons_self
  have aNe : a≠c := fun h => (List.nodup_cons.mp guardND).1 (List.mem_cons.mpr (.inl h))
  have qban : qBan.length≤3*d+q/1000 := by
    have dated : all.length+r≤d := by change ((a,c)::rest).length+r≤d; omega
    have h := guards_reserved_budget all dated L.state (by omega) bigK
    change (pairHeads all++BOut).length≤3*d at h
    have v := weight_busy priorBill q d (by omega) scale billMass
    have vg : BWeight.length≤q/1000 := by change 1000*BWeight.length≤q at v; omega
    simpa only [qBan,List.length_append] using Nat.add_le_add h vg
  have loss : 1000000*(U.g₀::U.g₁::U.centers).length≤q := core_count_tiny q K _ Klarge U.count
  have centerFit : U.centers.length+U.fixed.length≤qt := by
    simp only [List.length_cons] at loss
    change _+2≤q/1000000
    omega
  have qtScope : ∀ x∈W,(targetsInto L.core Q x).length≤2*qt := donorBound
  have Qroom : floor+qBan.length+U.centers.length+U.fixed.length+2*qt≤Q.length := by
    rw [Qlen]
    have h := actual_65_room q d qBan.length (U.centers.length+U.fixed.length)
      (2*qt) big scale qban (by change _≤qt+3; omega) (Nat.le_refl _)
    change floor+qBan.length+(U.centers.length+U.fixed.length)+2*qt+1≤q at h
    omega
  have wCap : BDonor.length≤q/1000 := by
    have raw := donor_busy_true L.core Q qt
    change qt*BDonor.length≤_ at raw
    have h := Nat.le_trans (Nat.mul_le_mul_left 2000000000 raw) contactMass
    have key : 2000000000*(qt*BDonor.length)=(2000000*qt)*(1000*BDonor.length) := by
      rw [Nat.mul_assoc,←Nat.mul_assoc 2000000 qt, Nat.mul_assoc 2000000 qt]
      ac_rfl
    have qt' : q≤2000000*qt := by change q≤2000000*(q/1000000); omega
    rw [key] at h
    have cap := Nat.le_trans (Nat.mul_le_mul_right _ qt') h
    have m := Nat.le_of_mul_le_mul_left cap (show 0<q by omega)
    omega
  have N : Room Q W qBan wBan floor U.centers.length U.steps.length U.fixed.length (2*qt) dLoss fLoss := by
    refine ⟨Qroom,?_,palette,Qnd,Wnd⟩
    change 1+(extraBan++BDonor).length+U.steps.length+2+dLoss+2*fLoss≤W.length
    rw [List.length_append]
    omega
  have floor0 : 0<floor := by change 0<(65*q+99)/100; omega
  obtain ⟨R,stock,addresses⟩ := U.choose_core_run L.core Q W qBan wBan a c aNe
    floor (2*qt) dLoss fLoss N floor0 qtScope toW toW' leftW rightW
  have narrower : GuardRun rest L.star q r :=
    ⟨fun p h => L.state.never p (List.mem_cons_of_mem _ h),
     fun p h => L.state.split p (List.mem_cons_of_mem _ h),L.state.outgoing,L.state.incoming,L.state.mass⟩
  have freeND := (List.nodup_cons.mp (List.nodup_cons.mp guardND).2).2
  have freeQ : pairHeads rest⊆Q := fun _ h => guardQ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have late : 65*q≤100*floor := by change _≤100*((65*q+99)/100); omega
  obtain ⟨f,fa,fc,centers,donors,fav⟩ :=
    U.favorable_closed_core R floor stock addresses Qlen Qnd narrower L.noLoops freeND freeQ
      (by omega) (by omega) late
  have cool (u : Fin T.order) (um : u∈U.centers) : outDegree L.star (f.image u)<q/3 :=
    unused_tails _ _ (fun h => (centers u um).2 (List.mem_append_left _ (List.mem_append_right _ h)))
  have quiet (u : Fin T.order) (um : u∈U.centers) : f.image u∉pairHeads rest :=
    fun h => (centers u um).2 (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  have payScale : 9*(r+rest.length)≤q := by
    simp only [List.length_cons] at count
    omega
  obtain ⟨F,nl,extra,out,state,nd,live,size,covers,keep,⟨original⟩⟩ :=
    U.pay_closed_core_original f L.star L.noLoops a c rest r L.state init.1 init.2 fa fc
      (fun u h => (centers u h).1) (fun u h => (donors u h).1) palette guardND
      freeQ quiet cool Qnd Qlen payScale (by omega) (by omega) L.safe fav
  let core := f.payment (fun _ => true)
  have coreSafe : ∀ e∈core,e∉(cliqueZone Q).edges := U.paid_core_outside f
    (fa.symm ▸ init.1) (fc.symm ▸ init.2) (fun u h => (centers u h).1) (fun u h => (donors u h).1) palette
  let next := L.advance rest core (f.payment_nodup _) (f.payment_available _) coreSafe
    F nl state nd live size covers
  have avoids (u : Fin T.order) (h : u∈finalLive U.fixed U.steps) (x : f.image u∈W) :
      f.image u∉BDonor := by
    rcases U.center_or_donor u h with h|h
    · subst u; exact False.elim (palette _ x (fa.symm ▸ init.1))
    · rcases h with h|h
      · subst u; exact False.elim (palette _ x (fc.symm ▸ init.2))
      · rcases h with h|h
        · exact False.elim (palette _ x (centers u h).1)
        · exact fun hh => (donors u h).2 (List.mem_append_right _ hh)
  let O := ((finalLive U.fixed U.steps).map f.image).filter (fun y => decide (y∈Q))
  have On : O.Nodup := (List.pairwise_map.mpr (U.live_distinct.imp_of_mem
    (fun h k no e => no (f.injectiveOn h k e)))).filter _
  have Osub : O⊆(U.g₀::U.g₁::U.centers).map f.image := by
    intro x hx
    have v := List.mem_filter.mp hx
    exact (U.occupied_literal f (fa.symm ▸ init.1) (fc.symm ▸ init.2)
      (fun u h => (centers u h).1) (fun u h => (donors u h).1) palette x).mp
        ⟨v.1,of_decide_eq_true v.2⟩
  have oc : O.length≤qt := by
    have m := On.length_le_of_subset Osub
    rw [List.length_map] at m
    simp only [List.length_cons] at m
    change U.centers.length+2≤qt at centerFit
    omega
  have recheck := replay_paid_donor_caps L.core f (fun _ => true) Q W qt qt
    (fun x h => by simpa only [Nat.two_mul] using donorBound x h) avoids oc
  refine ⟨⟨f,fa,fc,(fun u h => (centers u h).1),(fun u h => (donors u h).1),
    extra,out,keep,F,original,next,rfl,rfl,fun x h => by
      change (targetsInto (L.core++core) Q x).length≤2*qt
      simpa only [Nat.two_mul] using recheck x h⟩,?_,?_⟩
  · intro u hu
    apply Nat.lt_of_not_ge
    intro over
    apply (centers u hu).2
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true over⟩)
  · intro u hu bad
    exact (donors u hu).2 (List.mem_append_left _ bad)


/-- Preserve the original receipt API for existing callers. -/
theorem actual_closed_step {Q W : List (Fin w)} {a c : Fin w}
    {rest : List (Fin w×Fin w)} {r d : Nat} (L : ClosedLedger Q ((a,c)::rest) q r)
    (Qlen : Q.length=q) (Qnd : Q.Nodup) (Wnd : W.Nodup)
    (palette : ∀ x∈W,x∉Q)
    (guardND : (pairHeads ((a,c)::rest)).Nodup) (guardQ : pairHeads ((a,c)::rest)⊆Q)
    (count : r+(((a,c)::rest).length)≤d) (scale : 9*d≤q) (big : 2000000≤q)
    (Klarge : 3000000000000≤K)
    (priorBill : List (Fin w×Nat)) (billMass : mass priorBill Prod.snd≤3000000*q*d)
    (extraBan : List (Fin w))
    (dLoss fLoss : Nat)
    (Wroom : 1+extraBan.length+q/1000+U.steps.length+2+dLoss+2*fLoss≤W.length)
    (donorBound : ∀ x∈W,(targetsInto L.core Q x).length≤2*(q/1000000))
    (contactMass : 2000000000 * mass L.core
      (fun e => (if e.low∈Q then 1 else 0)+(if e.high∈Q then 1 else 0))≤q*q)
    (toW : ∀ y∈W,(targetsInto L.core W y).length≤dLoss)
    (toW' : ∀ y∈Q,(targetsInto L.core W y).length≤dLoss)
    (leftW : (targetsInto L.core W a).length≤fLoss)
    (rightW : (targetsInto L.core W c).length≤fLoss) :
    Nonempty (U.StepReceipt W L) := by
  obtain ⟨result,_,_⟩ := U.actual_closed_step_booked L Qlen Qnd Wnd palette guardND guardQ count
    scale big Klarge priorBill billMass extraBan dLoss fLoss Wroom donorBound contactMass
    toW toW' leftW rightW
  exact ⟨result⟩

end ClosedSource
end BHPT.SmallCore.Assisted
