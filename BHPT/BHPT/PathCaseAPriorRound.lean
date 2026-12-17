module
public import BHPT.PathCaseAPriorFee
public import BHPT.BinaryParameters

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor TerminalMoments
variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K} (X : U.Scaffold v)

theorem hub_total_pairs : X.hub.length≤g*v := by
  have h := List.Nodup.length_le_of_subset X.hub_key_nd
    (show X.hub.map hubKey⊆slotTable g v from by
      intro k q
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp q
      exact slot_in_table p.guest p.site)
  rw [List.length_map,slotTable,List.length_flatMap] at h
  simp only [List.length_map,List.length_finRange,DegreeLedger.sum_map_const] at h
  exact (Nat.mul_comm v g) ▸ h

theorem path_prior_dyadic (n Q C j : Nat) (f ε a : Rat) (f0 : 0<f) (ε0 : 0<ε) (a0 : 0<a)
    (v0 : 0<v) (few : g≤2*v) (stock : v*v≤2^n)
    (small : Q≤2^(C*(v.log2.log2+1)^j))
    (wideCut : pathDegreeSparseCutoff C j 48 (a/2000)≤v)
    (linkCut : pathDegreeSparseCutoff C j f⁻¹ (ε/4)≤v) :
    ((X.hub.length:Rat)/(v:Rat))*(24*(Q:Rat))/((2^n:Nat):Rat)≤a/2000 ∧
      ((Q:Rat)*f⁻¹)/((2^n:Nat):Rat)≤ε/4 := by
  let N : Rat := v
  have p : 0<N := Rat.natCast_pos.mpr v0
  have p0 := Rat.le_of_lt p
  have ni := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have q' := Rat.natCast_le_natCast.mpr (Nat.le_trans X.hub_total_pairs (Nat.mul_le_mul_right v few))
  rw [Rat.natCast_mul,Rat.natCast_mul (a:=2),Rat.natCast_ofNat] at q'
  change (X.hub.length:Rat)≤(2*N)*N at q'
  have hubs := Rat.mul_le_mul_of_nonneg_right q' ni
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.mul_one] at hubs
  let R : Rat := (2^n:Nat)
  have Rp : 0<R := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have R' : N*N≤R := by simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr stock
  have Nsmall : N≤R := by
    have p1 : 1≤N := Rat.natCast_le_natCast.mpr v0
    exact Rat.le_trans (by simpa only [Rat.one_mul] using (Rat.mul_le_mul_of_nonneg_right p1 p0)) R'
  have hi := Rat.le_of_lt (Rat.inv_pos.mpr Rp)
  have mass := path_degree_sparse_fee C j (by decide : (0:Rat)≤48)
    (Rat.mul_pos a0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2000))) wideCut small
  have link := path_degree_sparse_fee C j (Rat.le_of_lt (Rat.inv_pos.mpr f0))
    (Rat.mul_pos ε0 (Rat.inv_pos.mpr (by decide : (0:Rat)<4))) linkCut small
  have t := Rat.mul_le_mul_of_nonneg_right hubs
    (Rat.mul_nonneg (by decide : (0:Rat)≤24) (Rat.natCast_nonneg (a:=Q)))
  have u := Rat.mul_le_mul_of_nonneg_right mass p0
  have charge := Rat.mul_le_mul_of_nonneg_left R' (Rat.mul_nonneg (Rat.le_of_lt a0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<2000))))
  have charge' := Rat.mul_le_mul_of_nonneg_left Nsmall (Rat.mul_nonneg (Rat.le_of_lt ε0)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0:Rat)<4))))
  constructor
  · change ((X.hub.length:Rat)/N)*(24*(Q:Rat))/R≤a/2000
    apply Rat.le_of_mul_le_mul_right _ Rp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt Rp)]
    change _ ≤ (a/2000)*R
    simp only [Rat.div_def] at t u charge ⊢
    change _ ≤ a*2000⁻¹*N*N at u
    grind only
  · change ((Q:Rat)*f⁻¹)/R≤ε/4
    apply Rat.le_of_mul_le_mul_right _ Rp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt Rp)]
    change _≤ε*4⁻¹*N at link
    exact Rat.le_trans link charge'

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble TerminalMoments

/-- A fixed positive chord horizon and sample width. The only atom-size
dependence is the named finite logarithmic order requirement. -/
def priorChordHorizon (a : Rat) : Nat := natCeil (4000/a)

def priorChordWidth (a b : Rat) : Nat :=
  max 1 (natCeil (3+96*b)*priorChordHorizon a)

def priorChordCutoff (K : Nat) (a b : Rat) : Nat :=
  2^(max 16 ((5*K+1)*(14*priorChordWidth a b+2)*priorChordHorizon a))

theorem prior_chord_choice (K v : Nat) (a b : Rat) (a0 : 0<a) (b0 : 0≤b)
    (room : priorChordCutoff K a b≤v) :
    0<priorChordHorizon a ∧ 4000/a≤(priorChordHorizon a:Rat) ∧
    0<priorChordWidth a b ∧ natCeil (3+96*b)*priorChordHorizon a≤priorChordWidth a b ∧
    3+96*b≤(natCeil (3+96*b):Rat) ∧
    16≤v.log2 ∧ (5*K+1)*(14*priorChordWidth a b+2)*priorChordHorizon a≤v.log2^2 := by
  have x := Rat.mul_pos (by decide : (0:Rat)<4000) (Rat.inv_pos.mpr a0)
  change 0<4000/a at x
  have h := (natCeil_between (4000/a) (Rat.le_of_lt x)).1
  have h0 : 0<((priorChordHorizon a:Nat):Rat) := by
    change 4000/a≤((priorChordHorizon a:Nat):Rat) at h
    grind only
  have q := (natCeil_between (3+96*b) (by have t := Rat.mul_nonneg (by decide : (0:Rat)≤96) b0;grind only)).1
  let N := (5*K+1)*(14*priorChordWidth a b+2)*priorChordHorizon a
  have v0 := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) room
  have r := (Nat.le_log2 (Nat.ne_of_gt v0)).mpr room
  change max 16 N≤v.log2 at r
  have lo := Nat.le_trans (Nat.le_max_left _ _) r
  have square : v.log2≤v.log2^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨Rat.natCast_pos.mp h0,h,?_ ,Nat.le_max_right _ _,q,lo,
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) r) square⟩
  exact Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)

end BHPT.AtomPrep.PinMerge
