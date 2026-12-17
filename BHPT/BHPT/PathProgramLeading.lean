module
public import BHPT.PathProgramSampler
public import BHPT.PathCaseACropPinStock
public import BHPT.PathCaseAPairActualUpper
public import BHPT.TerminalPhysicalIdeal

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin PTilt
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}

def pathClipRate (c : Nat) := 6*((primaryMax c+primaryMin c/2)/(primaryMin c/2))
def pathClipCutoff (w K c : Nat) (a : Rat) :=
  pathDegreeSparseCutoff (2*prepCoeff w K) 10 (pathClipRate c) (a*a/8)

namespace PathOpening
variable (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (a0 : 0<a)
    (prices : PathPrices U n a ζ G)
    (cut : pathFillCutoff w K c≤hostOrder n)
    (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F P)
    (fine : pathTiltSeed c≤h)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Clean" => (A.S.expand_clean A.C A.high A.ok)

include c0 a0 in
theorem clip (big : pathClipCutoff w K c a≤N) :
    pathClipRate c*((A.bound*D₀:Nat):Rat)*((N:Nat):Rat)≤((N:Nat):Rat)^2*(a*a/8) := by
  obtain ⟨q,_,m⟩ := (primary_floor_ranges c0).2.2.2.2
  have p := Rat.mul_pos q (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have u : 0≤pathClipRate c := Rat.mul_nonneg (by decide)
    (Rat.mul_nonneg (by grind only) (Rat.le_of_lt (Rat.inv_pos.mpr p)))
  have thin := Nat.mul_le_mul A.frame.guard.rare
    (Nat.le_trans (Nat.le_succ _) A.frame.guard.degree)
  rw [←Nat.pow_add,prepLevel,←Nat.add_mul,←Nat.two_mul] at thin
  have bill := path_degree_sparse_fee _ _ u
    (Rat.mul_pos (Rat.mul_pos a0 a0) (Rat.inv_pos.mpr (by decide))) big thin
  have x := Rat.mul_le_mul_of_nonneg_right bill (Rat.natCast_nonneg (a:=N))
  unfold bound
  simp only [Rat.div_def] at x ⊢
  grind only

include s in
theorem batch_fits : Fits n A.deck.batch.family := by
  constructor
  · intro i
    have t := (A.deck.batch.rows i).edges
    have u := s.bounded i
    exact Nat.le_trans (Nat.le.intro t) u
  · rw [←s.full,←A.deck.batch.budget]
    exact Nat.le_add_right _ _

theorem active_clear (i : Fin g) (p : 0<(A.C i).count) : i∉A.J.badGuests :=
  A.keep.2.2 i (A.rows.active (by rw [←(A.counts i).1];exact p))

variable (I : A.S.D.Installed (hostOrder n))
    (O : ActualHubAllocation A.X.hub (A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius))
    (B : BulkBoard A.R (hostOrder n) 5)

include I O in
theorem ordinary_cost :
    B.ordinaryEdges≤((A.volume s stock).ordinary:Rat)+(tipsDue A.C:Rat) := by
  exact (A.S.trim A.C A.high A.ok).crop_paid_pin_volume I A.C (fun _ _=>Iff.rfl)
    B A.X O (A.batch_fits s) (A.volume s stock) rfl

local notation "Mark" => (fun a x=>SpurChain.marked (A.S.pathChanges A.C A.high A.ok Clean B a) x)
variable (bank : A.X.PathSourceBank A.J G)
    (T : PColorTargets bank.bank G)
    (original : T.remainder=A.J.residual)
    (laws : ∀ j,(B.cell j).source=(A.working c0 cut s stock fine).law j)


include c0 a0 I O prices laws original in
set_option maxHeartbeats 3200000 in
theorem leading (l1 : 1≤l) (big : pathClipCutoff w K c a≤N) (f : Edge N) :
    ((List.finRange g).map fun i=>B.readSeat.pathPairInterior Mark i f.low f.high).sum+
      B.before.pairTarget f≤((N:Nat):Rat)^2*((T).remainder f.low f.high-G.path)+
        ((N:Nat):Rat)^2*(a*a/8) := by
  obtain ⟨p,q,m⟩ := (primary_floor_ranges c0).2.2.2.2
  let V := A.volume s stock
  let src := A.R.pinType A.X
  have guards (j) : src j=none ∨ ∃ h∈A.X.hub,src j=some h.site ∧ h.guest=(B.job j).guest :=
    A.R.pin_type_owned A.X j
  have mass := A.actual_stock s stock
  have hp := A.stock_lower s stock c0
  rw [mass] at hp
  have pos : 0<(rosterLoadProfile A.X.hub n (Nat.succ_pos _)).stock := by grind only
  have t : 0<primaryMin c/2 := Rat.mul_pos p (Rat.inv_pos.mpr (by decide))
  have t' : primaryMin c/2≤1 := by simp only [Rat.div_def];grind only
  have m' : 1≤primaryMax c+primaryMin c/2 := by grind only
  have pay : 0≤(T).remainder f.low f.high-G.path := by
    have e := ((T).remainderRoom f.low f.high).1
    have g₀ := G.margin
    have p₀ := G.δ0
    simp only [Rat.div_def] at g₀
    grind only
  have quote : G.path≤Volume.fraction (n:=n) (debit A.C) := by
    rw [prices.path,A.edges];exact Rat.le_refl
  let goal := (T).remainder f.low f.high-G.path
  have reference := V.path_pair_reference A.J p q m (A.parents c0 cut) mass f.low f.high G.path quote
  have orig : A.J.residual f.low f.high-G.path=goal := by unfold goal;rw [original]
  rw [orig] at reference
  let booked := A.tiltBook c0 cut s stock fine
  have apply_to_fixed (parents : ParentLaws A.C N)
      (Q : PathJointBook A.J (V.input (A.normal c0) parents))
      (fixed : parents=A.S.preTiltParents A.C A.high A.ok B A.J (Nat.succ_pos _) p q m src)
      (ready : ∀ j,(B.cell j).source=Q.cutLaw (Nat.succ_pos _) t t' m' (src j))
      (pre : p1Joint (A.J.law none) (V.input (A.normal c0) parents) f.low f.high≤goal) :
      ((List.finRange g).map fun i=>B.readSeat.pathPairInterior Mark i f.low f.high).sum+
        B.before.pairTarget f≤((N:Nat):Rat)^2*goal+pathClipRate c*((A.bound*D₀:Nat):Rat)*((N:Nat):Rat) := by
    subst parents
    exact A.S.path_p1_contact_upper A.C A.high A.ok B Clean A.J V p q m t t' m' src guards
      A.regular pos A.active_clear (fun x=>A.incidence (.inl x)) (A.S.costed A.C A.high A.ok l1)
      (A.deck.batch.orders s) (A.ordinary_cost s stock I O B) Q ready f goal pay pre
  have equal := A.S.fixed_parent_laws A.C A.high A.ok (A.original c0 cut) B A.J
    (Nat.succ_pos _) p q m src
  exact Rat.le_trans (apply_to_fixed _ booked equal laws reference)
    (Rat.add_le_add_left.mpr (A.clip c0 a0 big))

end PathOpening

/-- The interior merge price uses its true inverse-host coefficient.
The scarce estimate is a *per-host* signed primary arrival, not
independence of the ordinary and marked contact events. -/
theorem path_clip_budget {v : Nat} (v0 : 0<v) (few : g≤2*v)
    {A ρ e η x : Rat} (p : 0<a) (u : 0≤A) (r : 0<ρ) (e0 : 0≤e)
    (arr : η≤a*a/8) (cal : 3*δ+4*(A*(ρ⁻¹*ρ⁻¹))*e≤a*a/8)
    (x0 : 0≤x) :
    (v:Rat)^2*(3*δ+(g:Rat)*(2*PathInteriorProbe.amplitude v A ρ)*e)+
      (v:Rat)^2*η+(v:Rat)^2*(a*a/8)≤(v:Rat)^2*((a/2)*(x+a)) := by
  have vp := Rat.natCast_pos.mpr v0
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr r)
  have good : 0≤PathInteriorProbe.amplitude v A ρ :=
    Rat.mul_nonneg (Rat.mul_nonneg u (Rat.le_of_lt (Rat.inv_pos.mpr vp))) (Rat.mul_nonneg inv inv)
  have h := Rat.natCast_le_natCast.mpr few
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have co := Rat.mul_le_mul_of_nonneg_right h
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) good)
  have m : (2*(v:Rat))*(2*PathInteriorProbe.amplitude v A ρ)=4*(A*(ρ⁻¹*ρ⁻¹)) := by
    have t := Rat.div_mul_cancel (a:=A) (Rat.ne_of_gt vp)
    unfold PathInteriorProbe.amplitude
    grind only
  rw [m] at co
  have f := Rat.mul_le_mul_of_nonneg_right co e0
  have ax := Rat.mul_nonneg (Rat.le_of_lt p) x0
  have a2 := Rat.mul_nonneg (Rat.le_of_lt p) (Rat.le_of_lt p)
  rw [←Rat.mul_add,←Rat.mul_add]
  apply Rat.mul_le_mul_of_nonneg_left _ (by have hh := Rat.mul_pos vp vp;grind only)
  simp only [Rat.div_def] at arr cal ⊢
  grind only

end BHPT.AtomPrep.Parity
