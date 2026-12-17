module
public import BHPT.PathProgramPriorFixed
public import BHPT.TerminalNativePinBudget

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary
variable {g n c d h w K k l v D r s E m z b : Nat} {F : Family g}
    {a ζ π ε δ τ u : Rat} {G : PColorScale} {U : Orders c d h}

def pathPanel (D b r : Nat) := (D+1)^r+(max D b+2*(max D b+1)^r)
def pathEnvelope (c : Nat) := primaryMax c+primaryMin c/2
def pathPinTollCutoff (w K c : Nat) (a u : Rat) :=
  PinToll.tollCutoff (2*pathGuardCoeff w K) 20 (pathAmp c) (pathFloor c a) (pathEnvelope c) u

private theorem panel_order (P : GuardScale v w K D b E m r z) :
    3*pathPanel D b r+E≤2^(128*z^2) := by
  let U := 2^z
  let W := U^2
  have z0 := P.pos
  have two : 2≤U := by simpa [U] using Nat.pow_le_pow_right (n:=2) (by decide) z0
  have d : D+1≤U := P.degree
  have t : b≤U := P.mask
  have f : E≤U := P.rare
  have us := Nat.mul_le_mul_left U two
  have p : U≤W := by unfold W;rw [Nat.pow_two];omega
  have q : max D b+1≤W := by unfold W;rw [Nat.pow_two];omega
  have j : W≤W^z := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<W by omega) (show 1≤z from z0)
  have a := Nat.pow_le_pow_right (show 0<W by omega) P.rad
  have c := Nat.le_trans (Nat.pow_le_pow_left q r) a
  have e := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans d p) r) a
  have order : 3*pathPanel D b r+E≤16*W^z := by unfold pathPanel;omega
  have high : 16≤U^4 := Nat.le_trans (by decide : 16≤2^4) (Nat.pow_le_pow_left two _)
  have room := Nat.mul_le_mul_right (W^z) high
  unfold W at room
  rw [←Nat.pow_mul,←Nat.pow_add] at room
  unfold U at room
  rw [←Nat.pow_mul 2 z (4+2*z)] at room
  unfold W at order
  rw [←Nat.pow_mul] at order
  refine Nat.le_trans order (Nat.le_trans room (Nat.pow_le_pow_right (by decide) ?_))
  rw [Nat.mul_add,Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm z 2,Nat.mul_assoc]
  have : z≤z*z := by simpa using Nat.mul_le_mul_left z z0
  omega

private theorem pin_precision_mono {α ρ M N u : Rat} (a : 0≤α) (r : 0<ρ)
    (m : 0≤M) (sm : M≤N) (p : 0<u) :
    PinToll.precision α ρ N u≤PinToll.precision α ρ M u := by
  let c := α^3*ρ⁻¹
  have s : 0≤c := Rat.mul_nonneg (Rat.pow_nonneg a) (Rat.le_of_lt (Rat.inv_pos.mpr r))
  have x := Rat.mul_nonneg (Rat.mul_nonneg s (by decide : (0:Rat)≤2)) m
  have y := Rat.mul_le_mul_of_nonneg_left sm (Rat.mul_nonneg s (by decide : (0:Rat)≤2))
  have m0 : 0<4*(3+c*2*M+c) := by grind only
  have n0 : 0<4*(3+c*2*N+c) := by grind only
  have big : 4*(3+c*2*M+c)≤4*(3+c*2*N+c) := by grind only
  change u/(4*(3+c*2*N+c))≤u/(4*(3+c*2*M+c))
  apply Rat.le_of_mul_le_mul_right _ m0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt m0)]
  have h := Rat.mul_le_mul_of_nonneg_left big (Rat.le_of_lt
    (Rat.mul_pos p (Rat.inv_pos.mpr n0)))
  change u/(4*(3+c*2*N+c))*(4*(3+c*2*M+c))≤u/(4*(3+c*2*N+c))*(4*(3+c*2*N+c)) at h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt n0)] at h
  exact h

structure PinTicks (c : Nat) (a u δ ζ π : Rat) : Prop where
  pos : 0<u
  small : u≤1
  sample : δ≤PinToll.precision (pathAmp c) (pathFloor c a) (8*primaryMax c) u
  price : π≤PinToll.precision (pathAmp c) (pathFloor c a) (8*primaryMax c) u
  inflate : ζ*((pathAmp c)^3*(pathFloor c a)⁻¹*pathEnvelope c)≤u/4

namespace PathOpening
variable {P : (i : Fin g)→BarePacking (F i)}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (c0 : 0<c) (a0 : 0<a) (prices : PathPrices U n a ζ G)
    (ticks : PinTicks c a u δ ζ π)
    (large : pathPinTollCutoff w K c a u≤hostOrder n)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (M : BulkSelection (A.offer c0 B T)) (margin : M.ζ=G.ζ)
    (old : M.old=A.X.skeletonEdges) (occupied : M.sk=A.X.occupied)
    (rare : M.Z=A.J.pin.exceptional) (rad : M.radius=A.X.bound.radius)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Old" => pathOld w K (hostOrder n) A.X.columnCap
local notation "Sk" => pathSkeleton w K (hostOrder n)
local notation "Win" => pathPanel D₀ (prepMask w K N) A.X.bound.radius
local notation "R" => (pathGuardCoeff w K)
local notation "E" => (admissionLimit D₀)

include margin old occupied rare rad prices ticks large a0 in
theorem pin_toll_for_original :
    PinFill.base N E (pathEnvelope c)≤1/4 ∧
    M.limit D₀ (M.guardCap D₀ Old Sk) (3*Win)
      (pathAmp c) G.jointFloor (pathEnvelope c) A.Z.loss δ (PinFill.cost N E (pathEnvelope c))≤u := by
  have count := (A.prior_guard M old occupied rare rad).2.2.2
  have t := panel_order A.frame.guard
  have q : 128*(prepLevel w K N)^2=R*(Nat.log2 (Nat.log2 N)+1)^20 := by
    unfold prepLevel pathGuardCoeff mergeLogDepth
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,show 10*2=20 by rfl]
    rw [←Nat.mul_assoc 8 (4^2),Nat.mul_assoc 128]
  rw [q] at t
  have space : M.guardCap D₀ Old Sk + 3*Win + E≤
      2^((2*R)*(Nat.log2 (Nat.log2 N)+1)^20) := by
    let j := R*(Nat.log2 (Nat.log2 N)+1)^20
    have m : 0<j := by
      unfold j
      rw [←q]
      exact Nat.mul_pos (by decide) (Nat.pow_pos A.frame.guard.pos)
    have u := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show j+1≤2*j by omega)
    rw [Nat.pow_succ] at u
    rw [Nat.mul_assoc]
    change _≤2^(2*j)
    change 3*Win+E≤2^j at t
    change M.guardCap D₀ Old Sk+Old≤2^j at count
    omega
  have p : 0≤pathAmp c := Rat.le_trans (by decide) (amp c).1
  have j := (primary_floor_ranges c0).2.2.2.2
  have h : 0≤pathEnvelope c := by
    have d := j.1
    have m := j.2.2
    unfold pathEnvelope; simp only [Rat.div_def];grind only
  have f := path_floor_pos c0 a0
  have h0 : 0≤B.bank.scale*primaryMax c := Rat.mul_nonneg B.bank.scale_nonneg
    (Rat.le_trans (by decide) j.2.2)
  have cap : B.bank.scale*primaryMax c≤8*primaryMax c := by
    rw [B.scale]
    exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (Rat.le_trans (by decide) j.2.2)
  have tol := pin_precision_mono p f h0 cap ticks.pos
  rw [prices.floor]
  apply PinToll.total_within_cutoff (2*R) 20 N A.Z.steps D₀ (M.guardCap D₀ Old Sk) (3*Win)
    E (Nat.succ_pos _) p f h h0 ticks.pos ticks.small space large (Rat.le_trans ticks.sample tol)
    (Rat.le_trans A.frame.tape.loss (Rat.le_trans ticks.price tol))
    (Rat.le_trans A.frame.tape.price (Rat.le_trans ticks.price tol))
  rw [margin,prices.zeta]
  exact ticks.inflate
end PathOpening
end BHPT.AtomPrep.Parity
