module
public import BHPT.SmallCoreExceptionalLightPairScales
public import BHPT.SmallCoreSelectedLightTips
public import BHPT.SmallCoreExceptionalLightOffer

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light NativeGuard
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
    {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
    {C : Fin 3→List (Fin (m+1+p))} {Q W : List (Fin (m+1+p))}
    {before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux}
    {back : List (Edge (m+1+p))} {tariff : GuardTariffs} {heads : Fin (m+1+p)→Nat}
    {degs tips fixed : List (Fin (m+1+p)×Nat)} {size d : Nat} {ix : List (Fin k)}
    (pairs : HeavyPairBook k (Fin (m+1+p)))

structure LightPhysicalScales (size : Nat) (ix : List (Fin k)) where
  deep : 1000000≤size
  cellND : ∀ c,(C c).Nodup
  cellQ : ∀ c,C c⊆Q
  cellRoom : ∀ c,size/3≤(C c).length
  occupancy : ∀ i∈ix,10000*((A.date i).selected.length+(A.date i).aux.length)≤size
  palette : Q++W⊆Z.outerLabels
  oldSafe : ∀ i∈ix,∀ u∈(A.old i),(A.image i).image u∈Z.outerLabels
  donors : ∀ i∈ix,∀ u∈(A.date i).donors,(A.image i).image u∈W
  smallSite : ∀ i∈ix,∀ u∈(jobs Z A C i).originalSelected,tipCount (trees i) u≤9*size
  minSite : ∀ i∈ix,∀ u∈(jobs Z A C i).originalSelected++(jobs Z A C i).originalAux,10^50≤tipCount (trees i) u
  stock : ∀ i∈ix,mass (jobs Z A C i).originalSelected (tipCount (trees i))≤10009*size
  combined : ∀ i∈ix,mass ((jobs Z A C i).originalSelected++(jobs Z A C i).originalAux) (tipCount (trees i))≤10^40*size

def lightNativeValid
    (before : ∀ i,∀ u∈(jobs Z A C i).old,(jobs Z A C i).seed.image u∈Q→u∈(jobs Z A C i).originalAux)
    (back : List (Edge N)) (tariff : GuardTariffs) (heads : Fin N→Nat)
    (degs tips fixed : List (Fin N×Nat)) (size d : Nat) (ix : List (Fin k))
    (left : List (Fin k)) (S : Z.LightWorld (t:=k)) : Prop :=
  left.Sublist ix ∧ S.meter.Caps size p ∧ (∀ x∈Q,S.load Z x≤10300*size) ∧
    ∃ M : NativeLoop Z A (C:=C) (Q:=Q) (W:=W) (before:=before) (back:=back)
        (tariff:=tariff) (baseHeads:=heads) (degreeOther:=degs) (tipOther:=tips)
        size d fixed left (S.carrier Z pairs), M.guard.tipBook.Perm S.invoice

local notation "valid" => (lightNativeValid Z A (W:=W) pairs before back tariff heads degs tips fixed size d ix)

include pairs in
theorem light_native_start (world : Z.HeavyWorld k)
    (loop : NativeLoop Z A (C:=C) (Q:=Q) (W:=W) (before:=before) (back:=back)
      (tariff:=tariff) (baseHeads:=heads) (degreeOther:=degs) (tipOther:=tips) size d fixed ix world)
    (pairRead : world.pairs=pairs) (caps : world.meter.Caps size p)
    (load : ∀ x∈Q,world.loads x≤10300*size) :
    valid ix (LightWorld.start Z world loop.guard.tipBook) := by
  cases world
  cases pairRead
  exact ⟨List.Sublist.refl _,caps,load,loop,.refl _⟩

set_option maxHeartbeats 2500000 in
theorem light_native_offer
    (sc : NativeMarchScales Z A (C:=C) (Q:=Q) (W:=W) (back:=back)
      (tariff:=tariff) (baseHeads:=heads) size ix fixed)
    (L : LightPhysicalScales Z A (C:=C) (Q:=Q) (W:=W) size ix)
    (small : d≤size) (i : Fin k) (left : List (Fin k)) (S : Z.LightWorld (t:=k))
    (ready : valid (i::left) S) (under : ¬S.alert Z Q (10200*size)) :
    ∃ wBan,∃ T : HeavyDatedJob.LightChoice Z (jobs Z A C i) S.history Q W [] wBan,
      ∀ B : T.Payment,valid left (S.advance Z (jobs Z A C) i B) := by
  obtain ⟨sub,caps,priorLoad,M,tipExact⟩ := ready
  let Gd := M.guard
  let J := jobs Z A C i
  let ban := Gd.mask Z A size
  have im : i∈ix := sub.subset List.mem_cons_self
  have budget : 5*ban.length≤W.length :=
    M.quotas.mask_room Z A L.deep small sc.degreeStop0 sc.tipStop0 sc.bank
  have hload : ∀ x∈Q,heads x+(S.carrier Z pairs).loads x≤10^41*size := by
    intro x xm
    calc
      _ ≤ 10^33*size+10300*size := Nat.add_le_add (sc.head x xm) (priorLoad x xm)
      _ = (10^33+10300)*size := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)
  have rev := Gd.reverse_rate Z A size rfl sc.reverse hload
  have fixedRead (u : Fin (trees i).order) (um : u∈(A.date i).aux) :
      (targetsInto (Z.internalDebits++S.history) W ((A.image i).image u)).length≤size/10^40 := by
    by_cases xq : (A.image i).image u∈Q
    · refine Nat.le_trans (rev _ xq) ?_
      apply (Nat.le_div_iff_mul_le (by decide +kernel)).mpr
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by decide +kernel : 10^40≤10^90)) (Nat.div_mul_le_self _ _)
    obtain ⟨nw,fits⟩ := sc.passive i im u um xq
    have pay := Gd.passive_rate Z A xq nw
    rw [DonorMeters.forestLoad_perm M.sameFixed] at pay
    exact Nat.le_trans pay fits
  let menu := VisibleWorldRates.from_actual Z A (world:=S.carrier Z pairs) (i:=i) size
    (A.date i).selected.length (sc.core i) ban (size/10000) sc.maxDonorLoss (size/10^40)
    sc.band (by have := L.deep;omega) sc.bank (sc.coreFits i im) (by have := L.occupancy i im;omega)
    budget (by omega) sc.donorLoss (Nat.le_refl _) sc.off sc.qND sc.wND (sc.visible i im) (sc.localCore i im)
    (Nat.le_refl _) (Gd.forward_rate Z A size sc.backgroundForward sc.forward sc.forwardTiny caps)
    (fun y hy=>Nat.le_trans (Gd.paid_W_bound Z A sc.degree y hy) sc.degreeFits)
    (fun y hy=>Nat.le_trans (rev y hy) sc.reverseFits) fixedRead
    (fun _ h=>List.mem_append_left _ (List.mem_append_left _ h))
  have room := menu.room
  rw [Nat.mul_comm size 333] at room
  obtain ⟨T⟩ := Z.original_date_light_offer (A.date i) S.history Q W ban C (A.kind i)
    L.deep sc.band room menu.visible L.cellND L.cellQ L.cellRoom menu.cap menu.spots
    menu.small (L.occupancy i im) menu.WtoQ menu.WtoW menu.QtoW menu.auxToW (L.donors i im)
    L.palette (L.oldSafe i im)
  refine ⟨ban,T,?_⟩
  intro B
  let next := S.advance Z (jobs Z A C) i B
  let Nw := S.postNative Z (jobs Z A C) pairs i B
  have fresh := (List.nodup_cons.mp M.clean).1
  obtain ⟨guard,quotas,unchanged,degrees,tipsNext⟩ := NativeReserve.advanceOriginalBooks Z A
    Gd M.quotas fresh sc.off Nw rfl (sc.large i im) (sc.degreeRoom i im) (sc.tipRoom i im)
  let loop := NativeLoop.mk guard quotas (unchanged.trans M.sameFixed) ((List.nodup_cons.mp M.clean).2)
  have credits : guard.tipBook.Perm next.invoice := by
    rw [tipsNext]
    exact (NativeGuard.light_tip_delta Z A (pairs:=pairs) B).append tipExact
  have caps' : next.meter.Caps size p := B.meter_caps Z S.meter caps
    (fun _ h=>List.mem_append_left _ (List.mem_append_left _ h)) sc.off (L.minSite i im) (L.combined i im)
    (by decide +kernel : 10000000000*10^40≤10^50) (by decide +kernel : 0<(10^50:Nat)) (L.stock i im)
  have nextLoad : ∀ x∈Q,next.load Z x≤10300*size := S.advance_load_cap Z _ i B size under (L.smallSite i im)
  exact ⟨(List.sublist_cons_self _ _).trans sub,caps',nextLoad,loop,credits⟩

theorem light_native_properties
    (sc : NativeMarchScales Z A (C:=C) (Q:=Q) (W:=W) (back:=back)
      (tariff:=tariff) (baseHeads:=heads) size ix fixed)
    {left : List (Fin k)} {S : Z.LightWorld (t:=k)} (ready : valid left S) :
    S.meter.Caps size p ∧ (∀ x∈Q,S.load Z x≤10300*size) ∧
      ∀ x∈Q,(targetsInto (Z.internalDebits++S.history) W x).length≤size/10^90 := by
  obtain ⟨_,caps,load,M,_⟩ := ready
  refine ⟨caps,load,M.guard.reverse_rate Z A size rfl sc.reverse ?_⟩
  intro x hx
  calc
    _ ≤ 10^33*size+10300*size := Nat.add_le_add (sc.head x hx) (load x hx)
    _ = (10^33+10300)*size := (Nat.add_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
