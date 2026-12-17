module
public import BHPT.SmallCoreExceptionalHeavyHeadQuote
public import BHPT.SmallCoreActualSelectedRoom

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.HeavyDateRoster
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy
variable {m k : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n R δ β p qual)
local notation "N" => (m+1+p)
variable {trees : Family k} (A : Z.HeavyDateRoster trees)
variable {Q W : List (Fin (m+1+p))} {world : Z.HeavyWorld k} {i : Fin k}

theorem targets_restrict_length {w : Nat} (E : List (Edge w)) (Q : List (Fin w)) (x : Fin w)
    (keep : Edge w→Bool) :
    (targetsInto (E.filter keep) Q x).length≤(targetsInto E Q x).length :=
  ((((List.filter_sublist (l:=E) (p:=keep)).filter _).map _).filter _).length_le

/-- The two cap directions are deliberately separate. The head bound
is much smaller than the bound at a donor. Reopening the guest's own
already-paid frame only removes edges from each of these readings. -/
def VisibleWorldRates.from_actual (size oc core : Nat) (wBan : List (Fin N))
    (cf dc fc : Nat)
    (qlen : Q.length=size) (depth : 1000≤size)
    (bank : 10000*size≤W.length) (coreFit : 1000*core≤W.length)
    (injectFit : 100*(oc+(A.date i).aux.length)≤size)
    (donorFit : 5*wBan.length≤W.length) (centerLoss : 10000*cf≤size)
    (donorLoss : 4*dc≤W.length) (auxLoss : fc≤size/10^40)
    (apart : ∀ y∈W,y∉Q) (qn : Q.Nodup) (wn : W.Nodup)
    (visibility : ∀ u∈(A.date i).later,(visibleNeighbors (T:=trees i) (old:=(A.date i).aux) u).length≤10^30+3)
    (cap : (A.date i).donors.length+(A.date i).later.length≤core)
    (spots : (A.date i).selected.length≤oc)
    (forward : ∀ x∈W,(targetsInto (Z.internalDebits++world.paid) Q x).length≤cf)
    (same : ∀ x∈W,(targetsInto (Z.internalDebits++world.paid) W x).length≤dc)
    (back : ∀ x∈Q,(targetsInto (Z.internalDebits++world.paid) W x).length≤dc)
    (fixedRead : ∀ u∈(A.date i).aux,
      (targetsInto (Z.internalDebits++world.paid) W ((A.image i).image u)).length≤fc)
    (banSup : world.meter.ban size p⊆wBan) :
    VisibleWorldRates Z A size Q W world i where
  wBan := wBan
  oc := oc
  core := core
  cLoss := cf
  dLoss := dc
  fLoss := fc
  ceiling := 10^30+3
  visible u um := visibility u ((A.date i).todo_names ▸ um)
  room := by
    rw [Nat.mul_comm size 333]
    exact actual_selected_visible_room Q W wBan size core oc (A.date i).aux.length cf dc fc
      qlen depth bank coreFit injectFit donorFit centerLoss donorLoss auxLoss apart qn wn
  cap := cap
  spots := spots
  small := centerLoss
  WtoQ x xm := Nat.le_trans (targets_restrict_length _ Q x _) (forward x xm)
  WtoW x xm := Nat.le_trans (targets_restrict_length _ W x _) (same x xm)
  QtoW x xm := Nat.le_trans (targets_restrict_length _ W x _) (back x xm)
  auxToW u um := Nat.le_trans (targets_restrict_length _ W _ _) (fixedRead u um)
  paidDonorMask := banSup

end BHPT.SmallCore.Regular.Layout.HeavyDateRoster
