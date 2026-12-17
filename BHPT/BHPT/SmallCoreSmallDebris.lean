module
public import BHPT.SmallCoreSmallPeelMeter
public import BHPT.SmallCoreAssistedSmallOriginalPanel
public import BHPT.SmallCoreAssistedSmallConcrete

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers DiffuseOwner
open DiffuseOwner.SampleSchedule.Plan
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {C : List (Fin (m+1+p))} {S₀ E : List (Edge (m+1+p))}

private theorem zero_waits {w : Nat} {F : Fin w→Tree} (A : List (OriginalFrame F)) (y : Fin w)
    (no : ∀ a∈A,∀ u∈a.2.pending,a.2.placed.image (a.2.parent u)≠y) :
    mass A (fun a => a.2.waitAt y)=0 := by
  unfold mass
  rw [show A.map (fun a => a.2.waitAt y)=A.map (fun _ => 0) by
    apply List.map_congr_left
    intro f fm
    exact no_wait_of_ne f.2 (fun _ h => no f fm _ h)]
  exact (mass_const A 0).trans (Nat.zero_mul _)

set_option maxHeartbeats 1000000 in
/-- Canonical final joins shared by both nonempty exceptional cases.
The late donor-only march may not invalidate the previously colored
ordinary residual, and counts the exact remaining duties of the
other original dates against the same donor ledger. -/
theorem debris_after_march_perm (r : RosterSource F G) {d k τ : Nat}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (largest : S.Largest) (P : Z.PeelRates)
    (kC : P.leafCap=k) (tC : P.leafThreshold=τ)
    (Gs : List (OriginalFrame Z.exceptionalFamily))
    (current : List (Edge (m+1+p))) (H : Graph (m+1+p))
    (invoice : List (Fin (m+1+p)×Nat)) (next : Z.PeelMeter P S.removed current invoice)
    (nameC : (Gs.map Sigma.fst).Perm C)
    (pay : current.Perm (S₀++Gs.flatMap bill))
    (rows : PassiveRows H p)
    (priorPanel : ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) current).edges↔e∈H.edges)
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k)
    (loc : ∀ f∈Gs,f.2.frameSite ((Z.exceptionPassive++C)++Z.restLabels))
    (beforeW : ∀ y∈Z.restLabels,mass Gs (fun f => f.2.waitAt y)≤forestLoad invoice y)
    (beforeQ : ∀ y∈Z.exceptionPassive++C,mass Gs (fun f => f.2.waitAt y)≤k)
    (capSite : τ+k/2≤k) (capDonor : DonorLoad n d (τ+k/2))
    (peelSizes : ∀ x∈Z.exceptionActive,2≤(Z.exceptionalFamily x).size ∧
      (Z.exceptionalFamily x).size≤P.leafCap ∧ (Z.exceptionalFamily x).coreLabels.length≤P.coreCap ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤P.coreCap) :
    Nonempty (Z.DebrisLedger r d k) := by
  let W := Z.restLabels
  let Q := Z.exceptionPassive++C
  have nd := (List.nodup_append.mp Z.exception_separate).1
  obtain ⟨late⟩ := Z.march_peeled P S largest nd (fun _ h => h) peelSizes _ next
  let all := late.frames++Gs
  have ids : (all.map Sigma.fst).Perm Z.exceptionActive := by
    rw [show all=late.frames++Gs from rfl,List.map_append,late.ids]
    exact (nameC.append_left _).trans (S.removed_partition (List.nodup_append.mp nd).1)
  have ndAll : (late.frames.map Sigma.fst++Gs.map Sigma.fst).Nodup := by
    simpa only [all,List.map_append] using (ids.nodup_iff.mpr ((List.nodup_append.mp nd).1))
  have lend := (List.nodup_append.mp ndAll).1
  have old : (current++late.added).Perm (all.flatMap bill) := by
    have a := pay.append_right late.added
    have b := List.perm_append_comm (l₁:=Gs.flatMap bill) (l₂:=late.added)
    have target : (Gs.flatMap bill++late.added).Perm (late.added++Gs.flatMap bill) := b
    have order : ((S₀++Gs.flatMap bill)++late.added).Perm ((S₀++late.added)++Gs.flatMap bill) := by
      simpa only [List.append_assoc] using target.append_left S₀
    have tail : ((S₀++late.added)++Gs.flatMap bill).Perm (all.flatMap bill) := by
      rw [show all=late.frames++Gs from rfl,List.flatMap_append]
      exact late.old.append_right _
    exact a.trans (order.trans tail)
  have panel (e : Edge (m+1+p)) :
      e∈(debitForest (cliqueZone Z.exceptionAndPassive) (current++late.added)).edges↔e∈H.edges := by
    rw [←priorPanel e,mem_debitForest,mem_debitForest,List.mem_append]
    exact ⟨fun h => ⟨h.1,fun b => h.2 (.inl b)⟩,
      fun h => ⟨h.1,(fun k => k.elim h.2 (fun c => late.addedOuter e c (clique_iff_onPanel.mp h.1)))⟩⟩
  have geometry : ∀ f∈all,f.2.frameSite Z.outerLabels := by
    intro f fm u um
    rcases List.mem_append.mp fm with fromLate|early
    · exact late.frameSites f fromLate u um
    have h := loc f early u um
    exact (List.mem_append.mp h).elim
      (fun a => List.mem_append_left _ ((List.mem_append.mp a).elim (List.mem_append_right _)
         (fun b => List.mem_append_left _ (S.remain b)))) (List.mem_append_right _)
  have smallW (y) (yw : y∈W) : mass all (fun f => f.2.waitAt y)≤τ+k/2 := by
    have h := late.waits y yw
    have rate := late.meter.load y
    rw [tC,kC] at rate
    change mass (late.frames++Gs) _≤_
    rw [mass_append_exact]
    exact Nat.le_trans (Nat.add_le_add_left (beforeW y yw) _) (Nat.le_trans h rate)
  apply Z.debris_of_frames r all (current++late.added) H late.meter.real ids old panel rows sizes geometry
  · intro y _ cap
    by_cases yw : y∈W
    · exact Nat.le_trans (smallW y yw) capSite
    change mass (late.frames++Gs) _≤_
    rw [mass_append_exact]
    by_cases yq : y∈Q
    · have zero : mass late.frames (fun f => f.2.waitAt y)=0 := by
        apply zero_waits _ y
        intro f fm u um hit
        have own := late.onlyOwner f fm u um (hit.symm ▸ yw)
        have who : f.1∈late.frames.map Sigma.fst := List.mem_map_of_mem fm
        rw [late.ids,←own,hit] at who
        have found : y∈S.removed := who
        have src := S.removed_original found
        have ad := List.nodup_append.mp ((S.removed_partition (List.nodup_append.mp nd).1).nodup_iff.mpr
            (List.nodup_append.mp nd).1)
        rcases List.mem_append.mp yq with p|c
        · exact (List.nodup_append.mp nd).2.2 y src y p rfl
        · exact ad.2.2 y found y c rfl
      rw [zero,Nat.zero_add]
      exact beforeQ y yq
    · have zero : mass Gs (fun f => f.2.waitAt y)=0 := by
        apply zero_waits _ y
        intro f fm u um hit
        have h := loc f fm _ (f.2.parentLive u um)
        rw [hit] at h
        exact (List.mem_append.mp h).elim yq yw
      rw [zero,Nat.add_zero]
      exact Z.one_wait_per_owner late.frames lend k (fun f h => cap f (List.mem_append_left _ h))
        late.onlyOwner y yw
  · intro y yw
    have step := Nat.mul_le_mul_left (10*d) (smallW y yw)
    unfold DonorLoad at capDonor ⊢
    exact Nat.le_trans (Nat.add_le_add_right step _) capDonor


theorem debris_after_march (r : RosterSource F G) {d k τ : Nat}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (largest : S.Largest) (P : Z.PeelRates)
    (kC : P.leafCap=k) (tC : P.leafThreshold=τ)
    (Gs : List (OriginalFrame Z.exceptionalFamily))
    (current : List (Edge (m+1+p))) (H : Graph (m+1+p))
    (invoice : List (Fin (m+1+p)×Nat)) (next : Z.PeelMeter P S.removed current invoice)
    (nameC : Gs.map Sigma.fst=C)
    (pay : current.Perm (S₀++Gs.flatMap bill))
    (rows : PassiveRows H p)
    (priorPanel : ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) current).edges↔e∈H.edges)
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k)
    (loc : ∀ f∈Gs,f.2.frameSite ((Z.exceptionPassive++C)++Z.restLabels))
    (beforeW : ∀ y∈Z.restLabels,mass Gs (fun f => f.2.waitAt y)≤forestLoad invoice y)
    (beforeQ : ∀ y∈Z.exceptionPassive++C,mass Gs (fun f => f.2.waitAt y)≤k)
    (capSite : τ+k/2≤k) (capDonor : DonorLoad n d (τ+k/2))
    (peelSizes : ∀ x∈Z.exceptionActive,2≤(Z.exceptionalFamily x).size ∧
      (Z.exceptionalFamily x).size≤P.leafCap ∧ (Z.exceptionalFamily x).coreLabels.length≤P.coreCap ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤P.coreCap) :
    Nonempty (Z.DebrisLedger r d k) := by
  exact Z.debris_after_march_perm r S largest P kC tC Gs current H invoice next (List.Perm.of_eq nameC)
    pay rows priorPanel sizes loc beforeW beforeQ capSite capDonor peelSizes

set_option maxHeartbeats 1000000 in
/-- Whole native small-remainder regime. Guarded star forests and
previously peeled donors are paid in the same host, with the same
one account per original site, before producing the exact passive
rows and unpaid demands. -/
theorem small_debris (r : RosterSource F G) {d k τ : Nat}
    (S : PeelRun Z.exceptionalFamily Z.exceptionPassive Z.exceptionActive C S₀)
    (largest : S.Largest) (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (prior : E.Perm S₀) (shape : 8*C.length≤p) (nonempty : C≠[])
    (sc : Scale n R δ) (ok : Accepted G n R (kept F m D))
    (thin : 40*BlockClass.theta R≤β) (passiveSmall : (p:Rat)≤BlockClass.theta R*(n:Rat))
    (τpos : 0<τ) (room : 10000*(Z.exceptionActive.length+width n R)≤Z.restLabels.length)
    (leafBudget : Z.exceptionActive.length*k≤τ*(Z.restLabels.length/100))
    (capSite : τ+k/2≤k) (capDonor : DonorLoad n d (τ+k/2))
    (smallPanel : (10^10+1)*Z.panelOrder C≤k)
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k) :
    Nonempty (Z.DebrisLedger r d k) := by
  let b := coreBudget n R
  let Q := Z.exceptionPassive++C
  let W := Z.restLabels
  have nd := (List.nodup_append.mp Z.exception_separate).1
  have CNd : C.Nodup := (List.nodup_append.mp nd).1.sublist S.remain_sublist_native
  have profile := Z.exceptional_profile sc ok (fun _ h => h)
  have cc : C.length≤Z.exceptionActive.length := CNd.length_le_of_subset S.remain
  obtain ⟨b0,tinyB,tinyK,massQ,fit,tinyW,bFit⟩ :=
    Z.small_concrete_rates S.remain CNd sc thin passiveSmall
  obtain ⟨x,xm⟩ := List.exists_mem_of_ne_nil C nonempty
  have past := profile x (S.remain xm)
  have bigQ := S.large_if_nonempty x xm n b past.1 past.2.1 past.2.2.1 past.2.2.2 b0 tinyB
  have p0 : 0<p := by have h := List.length_pos_iff.mpr nonempty;omega
  let L : Z.SmallLeafRates C := ⟨τ,k/2,k,τpos,Nat.le_trans (Nat.mul_le_mul_right _ cc) leafBudget,
    fun x h => sizes x (S.remain h),by
      have h := Nat.mul_le_mul_right (Z.panelOrder C) (by decide : 2≤10^10+1)
      omega⟩
  obtain ⟨A,pay,support,degree,exactBook,inside,emptyBook,sizeCore,starSupport,firstStar⟩ :=
    Z.small_layout_rows_full S run prior (some L) b (10^50) sc.npos b0 (by decide +kernel)
      p0 shape bigQ fit tinyB tinyK tinyW bFit massQ
      (fun y yC => let a := profile y (S.remain yC);⟨a.1,a.2.1⟩)
      (fun y yC => (profile y (S.remain yC)).2.2)
  obtain ⟨tipLoad,tipMass,book⟩ := exactBook L rfl
  obtain ⟨P,bC,kC,tC,dTh,initial,degreeBudget,capLeaves⟩ :=
    Z.peel_rates_explicit b k τ τpos sc.wpos sc.packed.bounds.1 room leafBudget
  obtain ⟨seed⟩ := Z.peel_meter_seed S run prior initial degreeBudget capLeaves
  have peelSizes (x) (h : x∈Z.exceptionActive) :
      2≤(Z.exceptionalFamily x).size ∧ (Z.exceptionalFamily x).size≤P.leafCap ∧
      (Z.exceptionalFamily x).coreLabels.length≤P.coreCap ∧
      (Z.exceptionalFamily x).coreGraph.edges.length≤P.coreCap :=
    ⟨(profile x h).1,by rw [kC];exact sizes x h,by rw [bC];exact (profile x h).2.2.1,
      by rw [bC];exact (profile x h).2.2.2⟩
  obtain ⟨next⟩ := Z.small_peel_meter S P seed A bC.symm dTh prior pay support degree
    (by simpa only [kC,tC] using tipLoad) (by simpa only [kC] using tipMass)
    degreeBudget capLeaves sizeCore starSupport firstStar
  let Gs := A.checked.dates
  have largeJ (f : ClosedGuest Z.exceptionalFamily (Z.panelOrder C) (10^50) n b) (h : f∈A.jobs) :
      2≤(Z.exceptionalFamily f.id).size := by
    have named : f.id∈A.jobs.map ClosedGuest.id := List.mem_map_of_mem h
    rw [A.names] at named
    exact (profile f.id (S.remain named)).1
  obtain ⟨oldW,oldQ⟩ := A.checked.waits largeJ
  have qBook : A.last.booked.Perm A.checked.newSiteCharge := by
    simpa only [emptyBook,List.append_nil] using A.checked.booked_eq book
  have smallQ (y) (yq : y∈Q) : mass Gs (fun f => f.2.waitAt y)≤k := by
    have h := A.last.bookingPeak y
    have eq := (qBook.map (fun row => if row.1=y then row.2 else 0)).sum_nat
    change forestLoad A.last.booked y=forestLoad A.checked.newSiteCharge y at eq
    rw [show ClosedGuest.waitingBill ([] : List (ClosedGuest Z.exceptionalFamily (Z.panelOrder C) (10^50) n b))=[] from rfl,
      List.append_nil,eq] at h
    exact Nat.le_trans (oldQ y yq) (Nat.le_trans h smallPanel)
  exact Z.debris_after_march r S largest P kC tC Gs A.E A.H _ next
    (A.checked.dates_ids.trans A.names) pay A.rows (A.original_panel Z) sizes
    (A.checked.frameSites inside) oldW smallQ capSite capDonor peelSizes

end BHPT.SmallCore.Regular.Layout
