module
public import BHPT.TerminalPinPaidLower

@[expose] public section

namespace BHPT.AtomPrep.PinSample
open Coins Nibble
variable {α : Type} [DecidableEq α]

/-- One hit per fibre: the exact exponential moment, valid for a
base on either side of one. No independence inside a fibre. -/
theorem binary_fibre_moment (S : List (FibreScore α)) {q : Rat} (q0 : 0<q)
    (one : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤1) :
    jointMean (S.map Prod.fst) (fun L => q^(fibreSum (S.map Prod.snd) L))=
      (S.map (fun f=>1+(q-1)*f.mean)).prod := by
  have proj := joint_fibre_product (S.map (fun f : FibreScore α => (f.1,(fun L => q^(f.2 L)))))
  simp only [List.map_map,Function.comp_def] at proj
  rw [←show (S.map (fun f => takeMean f.1.bank f.1.need (fun L => q^(f.2 L)))).prod=
    (S.map (fun f=>1+(q-1)*f.mean)).prod from ?_]
  · rw [←proj]
    apply congrArg (jointMean (S.map Prod.fst))
    funext L
    simpa only [List.map_map,Function.comp_def] using fibre_power (S.map Prod.snd) L q0
  · apply congrArg List.prod
    apply List.map_congr_left
    intro f hf
    rw [uniform_agreement f.1.bank f.1.need f.1.distinct f.1.enough
      (g:=fun L => 1+(q-1)*(f.2 L:Rat)) ?_]
    · rw [uniform_add,uniform_const,uniform_scale]; rfl
    · intro L len nd sub
      have n := one f hf L ⟨len,nd,sub⟩
      have h : f.2 L=0 ∨ f.2 L=1 := by omega
      rcases h with h|h <;> simp [h] <;> grind

/-- Rigorous lower-tail bound with exact drift factors.  The
numerical product can be paid later using any certified budget. -/
theorem binary_fibre_lower (S : List (FibreScore α)) {q : Rat} (q0 : 0<q) (q1 : q≤1)
    (one : ∀ f∈S,∀ L,f.1.Legal L→f.2 L≤1) (cap : Nat) :
    q^cap*jointMean (S.map Prod.fst)
      (fun L=>indicator (decide (fibreSum (S.map Prod.snd) L<cap)))≤
        (S.map (fun f=>1+(q-1)*f.mean)).prod := by
  rw [←binary_fibre_moment S q0 one,←joint_scale]
  apply joint_mono
  intro L _
  let a := fibreSum (S.map Prod.snd) L
  change q^cap*indicator (decide (a<cap))≤q^a
  by_cases h : a<cap
  · have b := Rat.mul_le_mul_of_nonneg_left (rat_pow_le_one (Rat.le_of_lt q0) q1 (cap-a))
      (Rat.pow_nonneg (Rat.le_of_lt q0) : 0≤q^a)
    have k : q^(a+(cap-a))=q^a*q^(cap-a) := by
      rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt q0),Rat.zpow_natCast,Rat.zpow_natCast]
    rw [Rat.mul_one,←k,show a+(cap-a)=cap by omega] at b
    simpa [indicator,h] using b
  · simp only [indicator,h,decide_false, Bool.false_eq_true,ite_false,Rat.mul_zero]
    exact Rat.pow_nonneg (Rat.le_of_lt q0)

end BHPT.AtomPrep.PinSample
