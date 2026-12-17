module
public import BHPT.PhysicalChargeInventory

@[expose] public section

/-! Actual load excluded by the guard is never saturated on a paid
branch. The original link invoice, not a repeated sample, specifies
the exact starting balance. -/
namespace BHPT.AtomPrep.Decomp.Stage
open PinMerge Coins Nibble FamilyAnchorState NativeAnchorRun AtomDecomposition Binary
variable {g v w l K : Nat} {F : Family g} (S : Stage F K w l v) (C : S.Crops)
    (X : S.uncut.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    {c L : Nat} (w0 : 0<w) (l0 : 0<l) (few : g≤2*v)
    (sc : AnchorScale w K v) (cheap : w≤(max 2 v.log2)^2)
    {pair : Nat} {p : Rat}
include w0 in
theorem tax_initial (hist : SkeletalHistory v g 1)
    (bills : hist.map Prod.fst=S.nonhubDegreeBills)
    (chron : X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse)
    (skel : ∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1)
    (K0 : w≤K) (v0 : 0<v)
    (pin : ∀ y,PinSample.fibreSum ((B.fixedScores (X.pinRow S.linkRates) y).map Prod.snd) q≤
      loadMultiple c*v)
    (y : Fin v) :
    w*labelMultiplicity (X.initialCharges (B.allocation paid)) y≤(8+loadMultiple c)*v := by
  rw [Nat.add_mul,S.fresh_credit X B paid]
  exact Nat.add_le_add (S.linked_skeleton X hist bills chron skel w0 K0 v0 y) (pin y)

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}
   {A Y : NativeAnchorState (S.result C) v O E} {W : List (Fin g)}
   (terms : DegreeTerms (S.result C) v c p)
   (N : NativeAnchorRun (S.sound C) p A W) (bal : A.cur.todoBalance W)
theorem tax_room : ((N.taxMenu bal terms (taxWeight (S.result C) w)
     (S.tax_width C terms.large sc cheap) (S.tax_inventory C few w0 l0)).map Alarm.cost).sum<1/16 :=
  N.tax_menu_cost bal terms (taxWeight (S.result C) w)
     (S.tax_width C terms.large sc cheap) (S.tax_inventory C few w0 l0)

theorem tax_afford (positive : 0<L) (rich : (8+3*loadMultiple c)*L≤w) :
    (8+loadMultiple c)*v+taxLimit v c≤w*thinLoad v L := by
  have a : v≤L*thinLoad v L := Nat.le_of_lt (Nat.lt_mul_div_succ v positive)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ rich)
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ a)
  rw [taxLimit,show 8+3*loadMultiple c=(8+loadMultiple c)+2*loadMultiple c by omega,
    Nat.add_mul (8+loadMultiple c)]
  exact Nat.le_refl _

theorem tax_strict
    (initial : ∀ y,w*labelMultiplicity A.cur.S.charges y≤(8+loadMultiple c)*v)
    (exactStart : A.cur.exactCharges)
    (positive : 0<L) (rich : (8+3*loadMultiple c)*L≤w)
    {tr : Trace v} {b : Nat} {H : List (HubPlacement v g)}
    (ready : Y.ShortReady H r pair (thinLoad v L) b)
    (pass : ∀ a∈N.taxMenu bal terms (taxWeight (S.result C) w)
     (S.tax_width C terms.large sc cheap) (S.tax_inventory C few w0 l0),a.fail Y tr=false) (y : Fin v) :
    labelMultiplicity Y.cur.S.charges y<Y.cur.S.hostCap := by
  have h := N.tax_menu_pass bal terms (taxWeight (S.result C) w)
     (S.tax_width C terms.large sc cheap) (S.tax_inventory C few w0 l0) pass y
  rw [tax_measured Y.cur ready.1.stocks,tax_measured A.cur exactStart] at h
  rw [ready.2.2.2.2.2.2]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h
    (Nat.le_trans (Nat.add_le_add_right (initial y) _) (tax_afford positive rich)))

end BHPT.AtomPrep.Decomp.Stage
