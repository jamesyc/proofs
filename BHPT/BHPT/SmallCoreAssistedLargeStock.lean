module
public import BHPT.SmallCoreAssistedNativeRun
public import BHPT.SmallCoreAssistedLargeDoubleBan
public import BHPT.SmallCoreAssistedLargeJobs

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

/-- All numeric inputs refer to a fixed original schedule and a fixed
earlier native picture. No later letter of the execution tape is an
input. The two incidence caps account for the complete donor stock,
including initial donor-block internal edges. -/
structure LargeRates (Q C W : List (Fin (m+1+p))) (b K : Nat) where
  qN : Q.Nodup
  wN : W.Nodup
  qLen : Q.length=p
  sep : ∀ y∈C,y∉Q
  outsideW : ∀ y∈W,y∉Q++C
  palette : ((Q++C)++W)⊆Z.outerLabels
  groups : 9*C.length≤p
  big : 2000000≤p
  bigK : 3000000000000≤K
  pos : 0<n
  startEdges : Nat
  startMass : Nat
  startQW : Nat
  startCW : Nat
  donorThreshold : Nat
  donorPos : 0<donorThreshold
  donorCap : Nat
  panelCap : Nat
  massRate : 2000000000*(n*startMass+C.length*(100*b*(3000000*p)))≤n*(p*p)
  donorRate : 2*(startEdges+C.length*b)≤donorThreshold*donorCap
  panelRate : n*startQW+100*b*((10^10+1)*p)≤n*panelCap
  Wroom : 1+p/1000+donorCap+b+3+max (donorThreshold+b) panelCap+
    3*(max panelCap startCW)≤W.length

variable {Q C W : List (Fin (m+1+p))} {b K q z : Nat} {A : Fin (m+1+p)→Tree}
  (M : Z.LargeRates Q C W b K)

/-- Each successive choice receives a physically proved residual,
and the two partitioned chronological ledgers count the identical
host edges. Guard triples are not supplied by an abstract callback. -/
structure LargeStock (done : List (Fin (m+1+p))) (jobs : List (LargeGuest A p K n b q z)) where
  prev : List (Edge (m+1+p))
  core : List (Edge (m+1+p))
  ignored : List (Edge (m+1+p))
  ignoredOff : ∀ e∈ignored,¬onPanel ((Q++C)++W) e
  old : Z.EarlyRun Z.hostGraph Z.internalDebits prev
  cut : OutsideReplay Q C p (LargeGuest.pairs jobs) done
  named : (Z.internalDebits++prev).Perm (ignored++(core++cut.physical.paid))
  off : ∀ e∈core,e∉(cutZone Q C).edges
  booked : List (Fin (m+1+p)×Nat)
  stepCount : done++jobs.map LargeGuest.id=C
  Cnd : C.Nodup
  guardND : (pairHeads (LargeGuest.pairs jobs)).Nodup
  pairIn : pairHeads (LargeGuest.pairs jobs)⊆Q
  massBook : mass booked Prod.snd≤done.length*(3000000*p)
  peakBook : ∀ (x : Fin (m+1+p)),forestLoad (booked++LargeGuest.waiting jobs) x≤(10^10+1)*p
  edgeCount : core.length≤M.startEdges+done.length*b
  massContact : n*mass core (qCost Q)≤n*M.startMass+done.length*(100*b*(3000000*p))
  panel : ∀ x∈Q,n*(targetsInto core W x).length≤n*M.startQW+100*b*forestLoad booked x
  donor : ∀ x∈W,(targetsInto core W x).length≤M.donorThreshold+b
  contact : ∀ x∈W,(targetsInto core Q x).length≤2*(p/1000000)
  unopened : ∀ x∈jobs.map LargeGuest.id,(targetsInto core W x).length≤M.startCW

namespace LargeStock
variable {done : List (Fin (m+1+p))} {jobs : List (LargeGuest A p K n b q z)}
  (B : Z.LargeStock M done jobs)

noncomputable def start_outside (L : List (LargeGuest A p K n b q z))
    (names : L.map LargeGuest.id=C) (Cnd : C.Nodup)
    {old core ignored : List (Edge (m+1+p))} (run : Z.EarlyRun Z.hostGraph Z.internalDebits old)
    (named : (Z.internalDebits++old).Perm (ignored++core))
    (ignoredOff : ∀ e∈ignored,¬onPanel ((Q++C)++W) e)
    (fresh : ∀ e∈core,e∉(cutZone Q C).edges)
    (guardND : (pairHeads (LargeGuest.pairs L)).Nodup)
    (pairIn : pairHeads (LargeGuest.pairs L)⊆Q)
    (length : core.length≤M.startEdges)
    (contacts : mass core (qCost Q)≤M.startMass)
    (QW : ∀ x∈Q,(targetsInto core W x).length≤M.startQW)
    (CW : ∀ x∈C,(targetsInto core W x).length≤M.startCW)
    (WW : ∀ x∈W,(targetsInto core W x).length≤M.donorThreshold+b)
    (WQ : ∀ x∈W,(targetsInto core Q x).length≤2*(p/1000000)) :
    Z.LargeStock M [] L := by
  refine ⟨old,core,ignored,ignoredOff,run,OutsideReplay.start Q C p (LargeGuest.pairs L),
    ?_,fresh,[],by simpa using names,Cnd,guardND,pairIn,by simp [mass],?_,?_,?_,?_,WW,WQ,?_⟩
  · simpa [OutsideReplay.start,AssistedPayments.start,AssistedPayments.paid] using named
  · intro x
    have weight := LargeGuest.waiting_peak L guardND x
    simp only [List.nil_append]
    omega
  · simpa using length
  · simpa using Nat.mul_le_mul_left n contacts
  · intro x hx
    simpa [forestLoad,mass] using Nat.mul_le_mul_left n (QW x hx)
  · intro x hx
    exact CW x (names ▸ hx)

noncomputable def start (L : List (LargeGuest A p K n b q z))
    (names : L.map LargeGuest.id=C) (Cnd : C.Nodup)
    {old : List (Edge (m+1+p))} (run : Z.EarlyRun Z.hostGraph Z.internalDebits old)
    (fresh : ∀ e∈Z.internalDebits++old,e∉(cutZone Q C).edges)
    (guardND : (pairHeads (LargeGuest.pairs L)).Nodup)
    (pairIn : pairHeads (LargeGuest.pairs L)⊆Q)
    (length : (Z.internalDebits++old).length≤M.startEdges)
    (contacts : mass (Z.internalDebits++old) (qCost Q)≤M.startMass)
    (QW : ∀ x∈Q,(targetsInto (Z.internalDebits++old) W x).length≤M.startQW)
    (CW : ∀ x∈C,(targetsInto (Z.internalDebits++old) W x).length≤M.startCW)
    (WW : ∀ x∈W,(targetsInto (Z.internalDebits++old) W x).length≤M.donorThreshold+b)
    (WQ : ∀ x∈W,(targetsInto (Z.internalDebits++old) Q x).length≤2*(p/1000000)) :
    Z.LargeStock M [] L :=
  start_outside Z M L names Cnd run (ignored:=[]) (by simp) (by simp) fresh guardND pairIn
    length contacts QW CW WW WQ


theorem charged_panel (x : Fin (m+1+p)) (hx : x∈Q) :
    (targetsInto B.core W x).length≤M.panelCap := by
  have h := B.peakBook x
  unfold forestLoad at h
  rw [mass_append_exact] at h
  have le : forestLoad B.booked x≤(10^10+1)*p := Nat.le_trans (Nat.le_add_right _ _) h
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (B.panel x hx) (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (100*b) le) (n*M.startQW)) M.panelRate)) M.pos

theorem charged_mass : 2000000000*mass B.core (qCost Q)≤p*p := by
  have r : done.length≤C.length := by
    have h := congrArg List.length B.stepCount
    simp only [List.length_append,List.length_map] at h
    omega
  have rLe := Nat.mul_le_mul_right (100*b*(3000000*p)) r
  have before := Nat.le_trans B.massContact (Nat.add_le_add_left rLe (n*M.startMass))
  have above := Nat.le_trans (Nat.mul_le_mul_left 2000000000 before) M.massRate
  have id : 2000000000*(n*mass B.core (qCost Q))=
      n*(2000000000*mass B.core (qCost Q)) := by ac_rfl
  rw [id] at above
  exact Nat.le_of_mul_le_mul_left above M.pos

theorem donor_ban_count :
    (busyForest (incidenceRows B.core W) M.donorThreshold).length≤M.donorCap := by
  have r : done.length≤C.length := by
    have h := congrArg List.length B.stepCount
    simp only [List.length_append,List.length_map] at h
    omega
  exact actual_busy_count _ _ _ _ M.donorPos (Nat.le_trans
    (Nat.mul_le_mul_left 2 (Nat.le_trans B.edgeCount
      (Nat.add_le_add_left (Nat.mul_le_mul_right b r) _))) M.donorRate)

end LargeStock
end BHPT.SmallCore.Regular.Layout
