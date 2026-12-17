module
public import BHPT.PathProgramFreshStart
public import BHPT.PathProgramPriorVariance
public import BHPT.PathProgramPriorWindow
public import BHPT.PathProgramWidths
public import BHPT.PathProgramMesh

@[expose] public section

/-! Choose τ and the host-load tolerance first; then width w and the
atom bound K. Only the final paint mesh and cutoff depend on K. -/
namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary FamilyAnchorState NativeAnchorRun FrozenHubCopies
open BulkSnapshot

/-- The physical proposal chart need not dominate the squared
work-law amplitude of a two-site signed observer. -/
def pathScoreChart (c : Nat) (a : Rat) :=
  max (pathChart c a) ((pathFloor c a)⁻¹*(pathAmp c)^2)

theorem path_score_geometric (c : Nat) (a : Rat) :
    pathChart c a≤pathScoreChart c a := by
  unfold pathScoreChart
  simp only [Rat.max_def]
  split <;> grind only

theorem path_score_pair (c : Nat) (a : Rat) :
    (pathFloor c a)⁻¹*(pathAmp c)^2≤pathScoreChart c a := by
  unfold pathScoreChart
  simp only [Rat.max_def]
  split <;> grind only

theorem path_score_single {c : Nat} {a : Rat} (c0 : 0<c) (a0 : 0<a) :
    (pathFloor c a)⁻¹*pathAmp c≤pathScoreChart c a := by
  have α := (PathOpening.amp c).1
  have α0 : 0≤pathAmp c := Rat.le_trans (by decide) α
  have v := Rat.mul_le_mul_of_nonneg_right α α0
  rw [Rat.one_mul,←show (pathAmp c)^2=pathAmp c*pathAmp c by simp [Rat.pow_succ]] at v
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left v
    (Rat.le_of_lt (Rat.inv_pos.mpr (path_floor_pos c0 a0)))) (path_score_pair c a)

def pathNativeWidth (c L : Nat) (a : Rat) : Nat :=
  max (1944*c+1) (max (10*L*L) ((8+3*loadMultiple (PathOpening.pathFreshScale c a))*L))

def pathNativeCuts (w K c k L : Nat) (a u τ ε εb : Rat) : List Nat :=
  let q := PathOpening.pathFreshScale c a
  let f := pathFloor c a
  let C := pathChart c a
  let α := pathAmp c
  [20,2^16,2^w,2^L,L,2*q,
    jointPriceLimit (k+5) w K ε (pathScoreChart c a),
    bulkAlarmCutoff K (k+5) ε (pathScoreChart c a),
    pathPriorCutoff w K c a u τ,
    sparseCut 4 (5*K) (PathOpening.priorVarianceCap c) τ (f⁻¹*α),
    priceLimit 4 24 48 τ (2*(f⁻¹*α*C^3)),
    nativeSignedCutoff 4 τ (pairCharge (5*K) q 1),
    nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3)),
    nativeSignedCutoff 4 τ (pairCharge (5*K) q (f⁻¹*α)),
    nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(f⁻¹*α*C^3))),
    pathWidthCutoff (prepCoeff w K) 10 L τ,
    bulkTestCutoff K 5 (pathGuardCoeff w K) 20 α f εb]

def pathNativeCutoff (w K c k L : Nat) (a u τ ε εb : Rat) : Nat :=
  (pathNativeCuts w K c k L a u τ ε εb).foldr Nat.max 0

private theorem cutoff_item {x : Nat} {A : List Nat} (mem : x∈A) : x≤A.foldr Nat.max 0 := by
  induction A with
  | nil => cases mem
  | cons a A ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih m) (Nat.le_max_right ..)

theorem path_native_cut {v w K c k L : Nat} {a u τ ε εb : Rat}
    (large : pathNativeCutoff w K c k L a u τ ε εb≤v) :
    ∀ x∈pathNativeCuts w K c k L a u τ ε εb,x≤v :=
  fun _ m=>Nat.le_trans (cutoff_item m) large

namespace PathOpening
variable {n g w K c d h l k : Nat} {F : Family g}
    {P : (i : Fin g)→BarePacking (F i)} {U : Orders c d h}
    {a u τ ε εb ζ π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (prices : PathPrices U n a ζ G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "chart" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "Charge" => (pathFreshScale c a)
local notation "rad" => A.X.bound.radius

/-- All deterministic gates required by the one chronological A proof.
The old/fresh menu cutoffs are literal (not observer-specific assumptions),
and the charge width is shared by the original host and the extra tax. -/
structure NativeRails (L pair : Nat) (u τ εb : Rat) : Prop where
  Lpos : 0<L
  Llog : L≤logPower N
  taxRich : (8+3*loadMultiple Charge)*L≤w
  wpos : 0<w
  lcheap : w≤(max 2 (N).log2)^2
  wbound : w≤N
  hosts : 20≤N
  degree : 2*Charge≤N
  priced : A.S.D.Ready (fun i=>(A.S.plans i).lowCut) w N (k+5) ε (pathScoreChart c a)
  slot : bulkAlarmCutoff K (k+5) ε (pathScoreChart c a)≤N
  prior : pathPriorCutoff w K c a u τ≤N
  oldPair : sparseCut 4 (5*K) (priorVarianceCap c) τ (G.jointFloor⁻¹*pathAmp c)≤N
  oldGate : priceLimit 4 24 48 τ (2*(G.jointFloor⁻¹*pathAmp c*(chart)^3))≤N
  newSource : nativeSignedCutoff 4 τ (pairCharge (5*K) Charge 1)≤N
  newGate : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*(chart)^3))≤N
  newPair : nativeSignedCutoff 4 τ (pairCharge (5*K) Charge (G.jointFloor⁻¹*pathAmp c))≤N
  newTurn : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(G.jointFloor⁻¹*pathAmp c*(chart)^3)))≤N
  body : PathWidths N w K l D₀ (prepMask w K N) A.bound A.X.columnCap rad pair L τ
  charge : topCut w K N+1≤thinLoad N L
  finance : (8+loadMultiple Charge)*N+taxLimit N Charge≤w*thinLoad N L
  bulk : bulkTestCutoff K 5 (pathGuardCoeff w K) 20 (pathAmp c) (pathFloor c a) εb≤N

include prices in
set_option maxHeartbeats 2800000 in
theorem native_rails (s : NormalStock n F) (l0 : 1≤l) (τ0 : 0<τ)
    {factor : Rat} (factor0 : 0≤factor)
    (L : Nat) (Lcap : thinFactor (τ/4) factor τ≤L)
    (high : pathNativeWidth c L a≤w)
    (large : pathNativeCutoff w K c k L a u τ ε εb≤N) (pair : Nat) :
    A.NativeRails (a:=a) (G:=G) L pair u τ εb := by
  have all := path_native_cut large
  have v20 : 20≤N := all 20 (by simp [pathNativeCuts])
  have v0 : 0<N := Nat.succ_pos _
  have log16 : 16≤(N).log2 := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr (all _ (by simp [pathNativeCuts]))
  have logW : w≤(N).log2 := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr (all _ (by simp [pathNativeCuts]))
  have logL : L≤(N).log2 := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr (all _ (by simp [pathNativeCuts]))
  have Lv : L≤N := all _ (by simp [pathNativeCuts])
  have Lg : L≤logPower N := by
    unfold logPower
    apply Nat.le_trans (Nat.le_trans logL (Nat.le_max_right ..))
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<max 2 (N).log2 by omega) (show 1≤10 by decide)
  have Wv : w≤N := Nat.le_trans logW (Nat.log2_le_self _)
  have cheap : w≤(max 2 (N).log2)^2 := by
    apply Nat.le_trans (Nat.le_trans logW (Nat.le_max_right ..))
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<max 2 (N).log2 by omega) (show 1≤2 by decide)
  have w0 : 0<w := by have p := Nat.le_trans (Nat.le_max_left .. : 1944*c+1≤pathNativeWidth c L a) high;omega
  have L0 := (thin_factor_spec (show 0<τ/4 by grind only) factor0 τ0 Lcap).1
  have sq : 10*L*L≤w := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) high
  have tax : (8+3*loadMultiple Charge)*L≤w :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) high
  have c0' : (0:Rat)≤chart := Rat.add_nonneg (by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))
  have c₁ : 0≤pathScoreChart c a := Rat.le_trans (by
    unfold pathChart TipBook.Tape.chartRate;rw [←prices.anchor];exact c0') (path_score_geometric c a)
  have ready : A.S.D.Ready (fun i=>(A.S.plans i).lowCut) w N (k+5) ε (pathScoreChart c a) :=
    ⟨all _ (by simp [pathNativeCuts]),w0,c₁,A.S.uncut_costed l0,A.deck.batch.orders s,A.S.cap,A.S.sound.no_hub,s.upper⟩
  have widths := (path_widths τ0 factor0 τ0 Lcap Lv (show 0<l by omega) sq A.frame.guard
    (all (pathWidthCutoff (prepCoeff w K) 10 L τ) (by simp [pathNativeCuts])) pair).1
  refine ⟨L0,Lg,tax,w0,cheap,Wv,v20,all _ (by simp [pathNativeCuts]),ready,?_,all _ (by simp [pathNativeCuts]),
    ?_,?_,all _ (by simp [pathNativeCuts]),?_,?_,?_,widths,light_charge L0 Lg A.frame.sc,tax_afford L0 tax,
    all _ (by simp [pathNativeCuts])⟩
  all_goals (try rw [prices.anchor]) <;> (try rw [prices.floor])
  all_goals exact all _ (by simp [pathNativeCuts,pathChart,TipBook.Tape.chartRate])

include prices in
theorem native_fresh_errors {L pair : Nat} (R : A.NativeRails (a:=a) (G:=G) L pair u τ εb)
    {δ : Rat} (δs : δ≤τ) (πs : π≤τ) (stock : τ*Price.rowCap (pathChart c a)≤1/2) :
    let β := τ*Price.rowSlope chart
    threeError N chart δ A.Z.loss (pathSkeleton w K N+(D₀+1)^rad) (pathOld w K N A.X.columnCap)≤β ∧
    rowLoss N (Program.pathRailWidth N w K l rad D₀ pair (thinLoad N L) (thinLoad N L)) chart β≤(N:Rat)/2 := by
  have chart0 : 0≤chart := Rat.add_nonneg (by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))
  have e := Nat.succ_pos (2*n)
  have h : τ*Price.rowCap chart≤1/2 := by rw [prices.anchor];exact stock
  exact ⟨R.body.three chart0 δs (Rat.le_trans A.frame.tape.loss πs),R.body.loss e chart0 h⟩

end PathOpening
end BHPT.AtomPrep.Parity
