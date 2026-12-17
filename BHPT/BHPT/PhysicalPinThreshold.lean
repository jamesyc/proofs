module
public import BHPT.PhysicalPinChord

@[expose] public section

/-! Explicit, drift-sensitive lower alarm for ordered injections.
The number of fibres does not enter the deviation charge. -/
namespace BHPT.AtomPrep.PinSample
open Coins Nibble Binary TerminalMoments FamilyAnchorState.NativeAnchorRun
variable {α : Type} [DecidableEq α]

private theorem scale_pow (x : Rat) (x0 : 0<x) (i j : Nat) :
    x^(i*j)=(x^i)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt x0),
      Rat.zpow_natCast,Rat.zpow_natCast,ih,Rat.pow_succ]

private theorem grid (n b : Nat) (b0 : 0<b) :
    (n:Rat)*(((n+1)*b:Nat):Rat)⁻¹≤1 := by
  have le := Rat.natCast_le_natCast.mpr
    (Nat.le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right (n+1) b0))
  have pos := Rat.natCast_pos.mpr (Nat.mul_pos (Nat.succ_pos n) b0)
  have u := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)] at u

theorem chord_low (S : List (FibreScore α)) (b m bits cap : Nat)
    (b0 : 0<b) (m0 : 0<m) (lim : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤b)
    (paid : (cap:Rat)+1+((m*bits:Nat):Rat)≤
      (m:Rat)*((m:Rat)+1)⁻¹*((b:Rat)⁻¹*(S.map FibreScore.mean).sum)) :
    jointMean (S.map Prod.fst)
      (fun L=>indicator (decide (fibreSum (S.map Prod.snd) L<b*cap)))≤((2:Rat)^bits)⁻¹ := by
  let k := S.length+1
  have k0 : 0<k := Nat.succ_pos _
  have q0 := lower_base_pos k (b*m) k0 (Nat.mul_pos b0 m0)
  have q1 := lower_base_le_one k (b*m) k0 (Nat.mul_pos b0 m0)
  have t := chord_fibre_lower S q0 q1 b0 lim cap
  rw [scale_pow _ q0,tilt_scaled _ _ _ k0 b0 m0] at t
  have g := lower_product_budget (S.map (chordRate b)) (k*b) m cap bits
    (Nat.mul_pos k0 b0) m0 (by
      intro p hp
      obtain ⟨f,l,rfl⟩ := List.mem_map.mp hp
      exact chord_range b b0 f (lim f l)) (by
      rw [List.length_map,show (S.map (chordRate b)).sum=(b:Rat)⁻¹*(S.map FibreScore.mean).sum
        from rat_sum_map_scale _ _ _]
      have q : (S.length:Rat)*((k*b:Nat):Rat)⁻¹≤1 := grid S.length b b0
      grind only)
  simp only [List.map_map,Function.comp_def] at g
  exact Rat.le_of_mul_le_mul_left (Rat.le_trans t g)
    (Rat.pow_pos (lower_base_pos _ _ (Nat.mul_pos k0 b0) m0))

def chordThreshold (D : Rat) (b m bits : Nat) : Nat :=
  natCeil ((m:Rat)*((m:Rat)+1)⁻¹*((b:Rat)⁻¹*D)-((m*bits:Nat):Rat)-2)

theorem chord_threshold (D : Rat) (b m bits : Nat) (b0 : 0<b) :
    (0<chordThreshold D b m bits →
      (chordThreshold D b m bits:Rat)+1+((m*bits:Nat):Rat) ≤
        (m:Rat)*((m:Rat)+1)⁻¹*((b:Rat)⁻¹*D)) ∧
    D≤((b*chordThreshold D b m bits:Nat):Rat)+((b*(m*bits+2):Nat):Rat)+D/((m:Rat)+1) := by
  let t := (m:Rat)*((m:Rat)+1)⁻¹*((b:Rat)⁻¹*D)-((m*bits:Nat):Rat)-2
  have h : (0<natCeil t→(natCeil t:Rat)<t+1) ∧ t≤(natCeil t:Rat) := by
    by_cases pos : 0≤t
    · exact ⟨fun _=>(natCeil_between t pos).2,(natCeil_between t pos).1⟩
    · have eq : natCeil t=0 := by
        unfold natCeil; simp only [Int.toNat_eq_zero,Rat.ceil_le_iff,Rat.intCast_zero]; grind only
      rw [eq]; simp; grind only
  have bpos := Rat.natCast_pos.mpr b0
  have mp : 0<(m:Rat)+1 := by have mnn := Rat.natCast_nonneg (a:=m);grind only
  have binv := Rat.mul_inv_cancel _ (Rat.ne_of_gt bpos)
  have minv := Rat.mul_inv_cancel _ (Rat.ne_of_gt mp)
  have eq : (b:Rat)*((m:Rat)*((m:Rat)+1)⁻¹*((b:Rat)⁻¹*D)) =
      (m:Rat)*((m:Rat)+1)⁻¹*D := by
    have u := congrArg (fun x=> (m:Rat)*((m:Rat)+1)⁻¹*(x*D)) binv
    grind only
  have price : (m:Rat)*((m:Rat)+1)⁻¹*D+D*((m:Rat)+1)⁻¹ = D := by
    have t' := congrArg (fun x=>x*D) minv
    grind only
  have up := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_of_lt bpos)
  change (0<natCeil t→_) ∧ _
  constructor
  · intro p
    have l := h.1 p
    change (natCeil t:Rat)+1+((m*bits:Nat):Rat)≤_
    unfold t at *
    grind only
  · rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.div_def]
    unfold chordThreshold
    unfold t at up

    grind only


theorem weighted_chord_tail (S : List (FibreScore α)) (b m bits : Nat)
    (b0 : 0<b) (m0 : 0<m) (lim : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤b) :
    jointMean (S.map Prod.fst) (fun L=>indicator (decide
      (fibreSum (S.map Prod.snd) L < b*chordThreshold (S.map FibreScore.mean).sum b m bits))) ≤
      ((2:Rat)^bits)⁻¹ := by
  let cap := chordThreshold (S.map FibreScore.mean).sum b m bits
  by_cases pos : 0<cap
  · exact chord_low S b m bits cap b0 m0 lim ((chord_threshold _ b m bits b0).1 pos)
  · have z : chordThreshold (S.map FibreScore.mean).sum b m bits=0 := Nat.eq_zero_of_not_pos pos
    simp only [z,Nat.mul_zero,Nat.not_lt_zero,decide_false,indicator,Bool.false_eq_true,ite_false,
      joint_const]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide)))

end BHPT.AtomPrep.PinSample
