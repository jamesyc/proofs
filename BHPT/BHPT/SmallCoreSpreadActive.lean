module
public import BHPT.SmallCoreSpreadIntegral
public import BHPT.SmallCoreSpreadSelectedStock

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open SpreadMarch Assisted ExceptionalSpread ExceptionalSelected RegularGreedy DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
  {k t : Nat} (r : Z.SpreadHyp A k) (B : Z.SpreadState A k t)
  {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

local notation "Q" => (spreadLabels Z A)
local notation "W" => Z.restLabels
local notation "N" => (m+1+p)
local notation "b₀" => (coreBudget n R)
local notation "d₀" => (List.length (spreadLabels Z A))
local notation "q₀" => (qStop (List.length (spreadLabels Z A)))

local notation "Ix" => (Fin (List.length (spreadLabels Z A)))
local notation "G₁" => (fun i : Ix => Z.exceptionalFamily (List.get Q i))


namespace SpreadPanel
variable (P : Z.SpreadPanel A S)

noncomputable def coreDelta := (P.ordered Z A S).flatMap (SpreadRow.paid Z A S)
noncomputable def bills := SpreadRow.ledger Z A S (P.ordered Z A S)

theorem room (i : Ix) (u) (um : u∈liveIDs Z A S i) : (P.f i).image u∈Q++W := by
  by_cases h : u∈siteIDs Z A S i
  · exact List.mem_append_left _ (P.center i u h)
  exact List.mem_append_right _ (P.donor i u um h)

theorem donorEdges (e) (em : e∈P.coreDelta Z A S) : e.low∈W ∨ e.high∈W := by
  obtain ⟨a,_,am⟩ := List.mem_flatMap.mp em
  have xu := label_sub Z A.M .spread a.i.property
  let J := S.source a.i.val a.i.property
  let O := A.M.original a.i.val xu
  apply payment_touches_donor (centers:=bothSites Z A S a.i.property) a.f W _ _ _ am
  · intro u um
    by_cases m : u∈bothSites Z A S a.i.property
    · exact Or.inl m
    exact Or.inr (a.donor u um m)
  intro u um v vm
  have subset := (both_sites_perm Z A S a.i.property).subset
  exact O.independent u (J.support (List.mem_append_left _ (subset um)))
    v (J.support (List.mem_append_left _ (subset vm)))

theorem coreFree (e) (em : e∈P.coreDelta Z A S) : ¬crossHits Q Z.exceptionPassive e := by
  rintro ⟨⟨x,xm,xe⟩,⟨y,ym,ye⟩⟩
  have no := (List.nodup_append.mp Z.exception_separate).2.2
  have xout : x∉W := fun h => no x (List.mem_append_left _
    (A.peel.remain (label_sub Z A.M .spread xm))) x h rfl
  have yout : y∉W := fun h => no y (List.mem_append_right _ ym) y h rfl
  have ne : x≠y := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
    x (A.peel.remain (label_sub Z A.M .spread xm)) y ym
  have touch := P.donorEdges Z A S e em
  unfold endpoint at xe ye
  grind

theorem paidCenter_out (layers : PaidLayers (P.copies Z A S) p) (i : Ix) (h : Fin p) :
    (P.f i).image (paidCenter (P.tape Z A S) layers i h)∉W := by
  rw [paidCenter,(P.tape Z A S).placed]
  exact fun a => (List.nodup_append.mp Z.exception_separate).2.2 _
    (List.mem_append_left _ (A.peel.remain (label_sub Z A.M .spread (List.get_mem Q _)))) _ a rfl

theorem paidHead_out (h : Fin p) : cyclicHead (m:=m) h∉W :=
  fun a => (List.nodup_append.mp Z.exception_separate).2.2 _
    (List.mem_append_right _ (Z.cyclicHead_mem h)) _ a rfl
end SpreadPanel

structure ActiveSpread (k : Nat) (tips : List (Fin N×Nat)) where
  panel : Z.SpreadPanel A S
  layers : PaidLayers (panel.copies Z A S) p
  before : List (Edge N)
  beforeRun : Z.EarlyRun Z.hostGraph Z.internalDebits before
  beforePay : before.Perm (A.last++panel.coreDelta Z A S)
  cut : NativeSpreadCut (A:=debitForest Z.hostGraph (Z.internalDebits++before))
    (panel.tape Z A S) layers (cyclicHead (m:=m)) S.positive
  after : List (Edge N)
  run : Z.EarlyRun Z.hostGraph Z.internalDebits after
  pay : after.Perm (A.last++panel.coreDelta Z A S++
    (List.finRange d₀).flatMap (fun i => (cut.guest i).paid))
  exactCut : ∀ e,e∈(List.finRange d₀).flatMap (fun i => (cut.guest i).paid) ↔
      crossHits (Z.actualSpreadLabels A) Z.exceptionPassive e
  stock : (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++after)).edges
  caps : ((panel.bills Z A S).add ⟨tips,[],[],[]⟩).Caps n d₀ p A.U.length k
  selectedSum : (panel.bills Z A S).Cost n p A.U.length b₀ d₀
  contact : ∀ y∈W,(targetsInto (panel.coreDelta Z A S) W y).length≤2*(q₀+b₀)
  touch : ∀ y∈W,(targetsInto (panel.coreDelta Z A S) Q y).length≤q₀+q₀

include r in
theorem pay_active_spread_columns (tips : List (Fin N×Nat))
    (size : mass tips Prod.snd+4*n*d₀≤tipStop n*(Z.restLabels.length/100))
    (cap : ∀ y,forestLoad tips y≤tipStop n+k/2)
    (tiny : 10^30*b₀≤n) : ∃ O : ActiveSpread Z A S k tips,
      ∀ j : Ix,100*(p:Rat)-(p:Rat)/1000≤
        (forestLoad ((O.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat) ∧
        (forestLoad ((O.panel.ordered Z A S).flatMap (SpreadRow.invoice Z A S)) ((Q).get j):Rat)≤100*(p:Rat)+(p:Rat)/1000 := by
  obtain ⟨P,tr,Y,rows,⟨layers⟩⟩ := native_spread_factor Z A S r tips size cap tiny
  have beforePay : Y.after.Perm (A.last++P.coreDelta Z A S) := by
    rw [SpreadPanel.coreDelta,←rows]
    exact Y.pay
  obtain ⟨cut,next,⟨run⟩,pay,exactCut⟩ := Z.pay_original_spread A S r.rates.active Y.run beforePay
    (P.coreFree Z A S) P.f (P.room Z A S) (P.tape Z A S) layers
  have joint := pay.trans (beforePay.append_right _)
  have stock := Z.selected_stock_from_spread_cut A joint (P.donorEdges Z A S) exactCut
  have caps := Y.caps
  rw [rows] at caps
  have length : (P.ordered Z A S).length=d₀ := by simp [SpreadPanel.ordered]
  have costs := SpreadRow.costs Z A S r (P.ordered Z A S)
  rw [length] at costs
  have bill := SpreadRow.cover Z A S r (P.ordered Z A S)
  have h : ∀ y,forestLoad (P.bills Z A S).clip y≤q₀+q₀ := by
    intro y
    have u := caps.clip y
    change forestLoad ((P.bills Z A S).clip++[]) y≤_ at u
    rw [List.append_nil] at u;exact u
  have hp : 0<q₀ := by have := S.large;have := r.rates.active;unfold qStop;omega
  have cols := columns Z A S r tips size cap Y tiny
  rw [rows] at cols
  exact ⟨⟨P,layers,Y.after,Y.run,beforePay,cut,next,run,joint,exactCut,stock,caps,costs,
    bill.ww_bound h hp,fun y ym => Nat.le_trans (bill.wq y ym) (h y)⟩,cols⟩
include r in
theorem pay_active_spread (tips : List (Fin N×Nat))
    (size : mass tips Prod.snd+4*n*d₀≤tipStop n*(Z.restLabels.length/100))
    (cap : ∀ y,forestLoad tips y≤tipStop n+k/2)
    (tiny : 10^30*b₀≤n) : Nonempty (ActiveSpread Z A S k tips) := by
  obtain ⟨O,_⟩ := pay_active_spread_columns Z A S r tips size cap tiny
  exact ⟨O⟩
end BHPT.SmallCore.Regular.Layout
