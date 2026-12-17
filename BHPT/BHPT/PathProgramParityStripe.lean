module
public import BHPT.PathProgramParityMeasured

@[expose] public section

namespace BHPT.PathCase.ParityOrientation
open Coins Nibble RawThin ParityRaw AtomPrep PinMerge
variable {v g c : Nat} (L : LeafRoster v g) (H : Graph v)
local notation "V" => (v:Rat)

structure Stripe (w : Rat) (e : Rat) : Prop where
  incoming : ∀ x, w*V-e≤((heads L H x).length:Rat)
  leaves : ∀ i, w*V-e≤((tips L H i).length:Rat)
  pairs : ∀ i j,L.apart i j→
    w*w*V-e≤((joints L H i j).length:Rat) ∧ ((joints L H i j).length:Rat)≤w*w*V+e

variable {r s p : Rat}

private theorem clip_single (x w : Rat) (v1 : 1≤V)
    (low : w≤x) (maxw : w≤1) :
    w*V-1≤(V-1)*x := by
  have m := Rat.mul_le_mul_of_nonneg_left low (show 0≤V-1 by grind only)
  grind only

private theorem clip_pair (x y w : Rat) (v2 : 2≤V)
    (w0 : 0≤w) (low : w≤x) (other : w≤y) (cap : x≤1) (cap' : y≤1)
    (close : x*V≤w*V+2) (next : y*V≤w*V+2) :
    w*w*V-2≤(V-2)*x*y ∧ (V-2)*x*y≤w*w*V+4 := by
  have h := Rat.le_trans low cap
  have x0 := Rat.le_trans w0 low
  have y0 := Rat.le_trans w0 other
  have pr := Rat.mul_nonneg x0 y0
  have m := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left other w0)
    (Rat.mul_le_mul_of_nonneg_right low y0)
  have tw := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h w0) (by simpa using h : w*1≤1)
  have lower := Rat.mul_le_mul_of_nonneg_left m (show 0≤V-2 by grind only)
  have upper := Rat.mul_le_mul_of_nonneg_right close y0
  have up := Rat.mul_le_mul_of_nonneg_right next w0
  constructor <;> grind only

private theorem clip_forecast (z : Nat) (v0 : 0<v) (w start fee : Rat)
    (lower : (z:Rat)*(V⁻¹*w)≤start)
    (many : V≤(z:Rat)+fee) (f0 : 0≤fee) (w0 : 0≤w) (w1 : w≤1) :
    w*V-fee≤start*V := by
  have n := Rat.natCast_pos.mpr v0
  have h := Rat.mul_le_mul_of_nonneg_right lower (Rat.le_of_lt n)
  have r := Rat.mul_le_mul_of_nonneg_right many w0
  have c := Rat.mul_le_mul_of_nonneg_left w1 f0
  rw [Rat.mul_assoc,Rat.mul_comm _ V,←Rat.mul_assoc V,Rat.mul_inv_cancel _ (Rat.ne_of_gt n)] at h
  grind only

variable (O : List (Edge v))
  {P : BulkPaint v g c} {X : List (P3Read v g c)} {s : Fin g→Rat} {k : BulkKeep v g}
  {J₀ J₁ J₂ J : List (Fin g)} {n₀ : J₀.Nodup} {n₁ : J₁.Nodup} {n₂ : J₂.Nodup}
  {nJ : J.Nodup} {δ t p ρ : Rat}
local notation "Raw" => fullRawMenu (v:=v) J₀ J₁ J₂ n₀ n₁ n₂ J nJ


 
variable (θ : P3Outer L (skipped O) (fullRawMenu J₀ J₁ J₂ n₀ n₁ n₂ J nJ) P X δ p ρ s k)

set_option maxHeartbeats 650000 in
theorem measured_stripe
    (v2 : 2≤v) (dt : δ<t)
    (p0 : 0≤p) (r : Rat) (r0 : 0≤r) (pr : p*r≤1)
    (rates : ∀ i,r≤s i)
    (stay : ∀ i, p*s (L.guest i)≤1 ∧ p*s (L.guest i)*V≤p*r*V+2)
    (shield : Remove (rawGraph (raw θ.tape)) H⊆O)
    (enough : v≤L.count)
    (R F C D PC : Nat)
    (physical : ∀ x,edgeIncidence x (Remove (rawGraph (raw θ.tape)) H)+
      edgeIncidence x (Remove H (rawGraph (raw θ.tape)))≤R)
    (row : ∀ i,edits (List.finRange v) (rawAllowed (raw θ.tape) i) (L.allowed i)≤F)
    (col : ∀ x,edits (List.finRange g) (fun i=>rawAllowed (raw θ.tape) i x)
      (fun i=>L.allowed i x)≤C)
    (guests : ∀ i,L.guestCount i≤2)
    (cap : ∀ x,L.parentCount x≤PC)
    (spine : ∀ x,((oldNeighbors O x).length+1)*PC≤D)
    (e : Rat) (inflow : t*V+(D:Rat)+2*(C:Rat)≤e)
    (joints : t*V+2*(R:Rat)+2*(F:Rat)+4≤e) :
    Stripe L H (p*r) e := by
  have v0 : 0<v := by omega
  have nonneg := Rat.mul_nonneg p0 r0
  have v2' : 2≤V := by simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr v2
  obtain ⟨single,pair⟩ := lifts L O θ dt
  have low (i) := Rat.mul_le_mul_of_nonneg_left (rates i) p0
  constructor
  · intro x
    have a := inbound L O H θ dt v0 2 C x guests shield (col x)
    have n := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_trans enough
      (many_candidates L O PC cap x)) (Nat.add_le_add_left (spine x) _))
    rw [Rat.natCast_add] at n
    have m := clip_forecast _ v0 _ _ _ (forecast_lower L (skipped O) p s x p0 r rates)
      n Rat.natCast_nonneg nonneg pr
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at a
    grind only
  · intro i
    have z := (singleStar_bounds L H t p s (raw θ.tape) v0 R F i physical row (single i)).1
    have a := single_rate L i v0 p s
    have b := clip_single _ _ (show 1≤V by grind only) (low (L.guest i)) pr
    have x := Rat.natCast_nonneg (a:=R)
    have y := Rat.natCast_nonneg (a:=F)
    rw [Rat.natCast_add] at z
    grind only
  · intro i j ne
    have z := pairStar_bounds L H t p s (raw θ.tape) v0 R F i j ne physical row (pair i j ne)
    have a := pair_rate L ne v0 p s
    have b := clip_pair _ _ _ v2' nonneg (low (L.guest i)) (low (L.guest j)) (stay i).1
      (stay j).1 (stay i).2 (stay j).2
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at z
    grind only

end BHPT.PathCase.ParityOrientation
