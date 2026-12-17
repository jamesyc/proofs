module
public import BHPT.SmallCoreActualLargeEntry
public import BHPT.SmallCoreLargeMarchJoin
public import BHPT.SmallCoreLargeResidual
public import BHPT.SmallCoreActualDebrisDispatch

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n p : Nat}
  {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual)

local notation "N" => (m+1+p)
local notation "W" => Z.restLabels
local notation "b" => (coreBudget n Paper.R)
local notation "τ" => (Paper.actualOldSlack n)

/-- Last active-party cut ticket, with exact named originals and no
additional abstract availability or matching assumption. -/
structure PaidLargeTape (A : Z.NativeAuxTape) (k : Nat) where
  paid : List (Edge N)
  spreadPaid : List (Edge N)
  selectedPaid : List (Edge N)
  corePaid : List (Edge N)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits paid
  split : paid.Perm (A.last++spreadPaid++selectedPaid++corePaid)
  spread_exact : ∀ e,onPanel Z.exceptionAndPassive e →
    (e∈spreadPaid ↔ crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e)
  selected_exact : ∀ e,e∈selectedPaid↔onPanel A.U e
  core_scope : ∀ e∈corePaid,(e.low∈W ∨ e.high∈W) ∨
    (e.low∉Z.exceptionPassive ∧ e.high∉Z.exceptionPassive)
  frames : List (OriginalFrame Z.exceptionalFamily)
  names : (frames.map Sigma.fst).Perm A.U
  invoice : paid.Perm (A.peelPaid++frames.flatMap bill)
  frameScope : ∀ f∈frames,f.2.frameSite ((Z.exceptionPassive++A.U)++W)
  donorFence : ∀ f∈frames,∀ a : {e // e∈PartialEmbedding.ownedSource
      (Z.exceptionalFamily f.1).graph f.2.live (fun _=>true)},
      ((f.2.placed.transport a).low∈W ∨ (f.2.placed.transport a).high∈W) →
        a.val.low∈(Z.exceptionalFamily f.1).coreLabels ∧ a.val.high∈(Z.exceptionalFamily f.1).coreLabels
  degree : ∀ y∈W,(targetsInto (Z.internalDebits++paid) W y).length≤(List.length W)/6+b+width n Paper.R
  waitW : ∀ y∈W,mass frames (fun f => f.2.waitAt y)≤τ+k/2
  waitOther : ∀ y∈Z.exceptionPassive++A.U,mass frames (fun f => f.2.waitAt y)≤k

theorem close_paid_large (A : Z.NativeAuxTape) (r : RosterSource F G) {d k : Nat}
    (P : Z.PaidLargeTape A k) (largest : A.peel.Largest) (included : A.peelPaid⊆A.pre.payment)
    (sc : Scale n Paper.R Paper.δ) (ok : Accepted G n Paper.R (kept F m D))
    (wmin : Paper.farRate≤β) (τpos : 0<τ)
    (budget : Z.exceptionActive.length*k≤τ*((List.length W)/100))
    (cap : τ+k/2≤k) (donor : DonorLoad n d (τ+k/2))
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k) :
    Nonempty (Z.DebrisLedger r d k) := by
  obtain ⟨rests,⟨rows⟩,_⟩ := Z.native_large_residual A included P.spread_exact
    P.selected_exact P.core_scope P.run P.split
  have bank := Paper.actual_rest_margin Z wmin
  have room : 10000*(Z.exceptionActive.length+width n Paper.R)≤(List.length W) := by
    have le : 10000≤10^108 := by decide +kernel
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (by simpa only [exceptionActive,List.length_map] using bank)
  have profile := Z.exceptional_profile sc ok (fun _ h => h)
  exact Z.large_debris_from_native_frames r A.peel largest P.run P.frames P.names P.invoice
    A.pre.H rows rests P.frameScope P.donorFence
    (fun y yw => Nat.le_trans (P.degree y yw) (by omega)) P.waitW P.waitOther τpos
    sc.wpos sc.packed.bounds.1 room budget cap donor
    (fun x h => ⟨(profile x h).1,sizes x h,(profile x h).2.2⟩)

/-- Isolate just the native selected march, not the assisted stage,
passive residual graph, peeled-donor completion or original packing. -/
def FinishSelected : Prop :=
  ∀ (k : Nat) (A : Z.NativeAuxTape) (B : Z.AuxPrefixBook A.M A.pre A.peelPaid),
    Scale n Paper.R Paper.δ → Accepted G n Paper.R (kept F m D) →
    Paper.farRate≤β → (p:Rat)≤BlockClass.theta Paper.R*(n:Rat) →
    n≤k → k≤4*n → p<8*A.U.length → 0<τ →
    2*(p+Z.roster.debris.length)≤k →
    (∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k) →
    A.peel.Largest → A.DonorStock Z → A.DonorBound Z →
    (∀ y,forestLoad B.tips y≤τ+k/2) →
    mass B.tips Prod.snd≤A.M.assisted.length*k →
    (∀ y∈W,(targetsInto (Z.internalDebits++A.last) A.U y).length≤A.U.length/10000000000+1) →
    LargeStock.AssistedDebt B.donors A.U.length p A.M.assisted.length →
    DegreeForecast B.degrees (List.length W) b A.M.assisted.length →
    Nonempty (Z.PaidLargeTape A k)

theorem actual_large_debris (r : RosterSource F G) {d k : Nat}
    (sc : Scale n Paper.R Paper.δ) (ok : Accepted G n Paper.R (kept F m D))
    (wmin : Paper.farRate≤β) (passive : (p:Rat)≤BlockClass.theta Paper.R*(n:Rat))
    (nk : n≤k) (hk : k≤4*n) (τpos : 0<τ)
    (budget : Z.exceptionActive.length*k≤τ*((List.length W)/100))
    (half : 2*(p+Z.roster.debris.length)≤k)
    (cap : τ+k/2≤k) (donor : DonorLoad n d (τ+k/2))
    (sizes : ∀ x∈Z.exceptionActive,(Z.exceptionalFamily x).size≤k)
    (finish : Z.FinishSelected) :
    Z.LargeDebris r d k := by
  intro C S₀ E S biggest early previous unchanged _ large
  have thin : 40*BlockClass.theta Paper.R≤β :=
    Rat.le_trans (show 40*BlockClass.theta Paper.R≤Paper.farRate by decide +kernel) wmin
  obtain ⟨A,ids,_,_,maximum,free,occupied,included,B,loads,mass,contact,debt,forecast⟩ :=
    Z.native_large_with_actual_rates S biggest early previous unchanged sc ok thin passive
      large τpos half budget sizes
  obtain ⟨P⟩ := finish k A B sc ok wmin passive nk hk (ids.symm ▸ large) τpos half sizes maximum free occupied
    loads mass contact debt forecast
  exact Z.close_paid_large A r P maximum included sc ok wmin τpos budget cap donor sizes

end BHPT.SmallCore.Regular.Layout
