module
public import BHPT.AtomPinJointCredit

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies

open Coins Nibble
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

abbrev SourceWeights (H : List (HubPlacement v g)) :=
  (h : {h // h∈H})→Fin h.val.pins→Nat

noncomputable def fixedScores (w : SourceWeights H) (x : Fin v) : List (PinSample.FibreScore B.Copy) :=
  H.attach.map (fun h => (B.fibre h,B.fixedCredit h (w h) x))

theorem fixed_stock (w : SourceWeights H) (x : Fin v) :
    (B.fixedScores w x).map Prod.fst=B.stock := by
  simp only [fixedScores,stock,List.map_map,Function.comp_def]

noncomputable def fixedDrift (w : SourceWeights H) (x : Fin v) : Rat :=
  (H.attach.map (fun h => (Series (w h):Rat)*
    ((B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip=x)):Rat)*
      ((B.fibre h).bank.length:Rat)⁻¹)).sum

theorem fixed_drift (w : SourceWeights H) (x : Fin v) :
    ((B.fixedScores w x).map PinSample.FibreScore.mean).sum=B.fixedDrift w x := by
  simp only [fixedScores,fixedDrift,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro h _
  exact B.fixed_credit_mean h (w h) x

/-- One genuine paid allocation simultaneously passes any fixed
catalogue of original weighted label demands whose true pre-draw
conditional means obey the explicit budget. No independent pin
positions or exact physical fixed-label capacity are assumed. -/
theorem choose_fixed_credits {β : Type} (T : List β) (w : β→SourceWeights H)
    (x : β→Fin v) (cap : β→Nat) (s : Rat) (s0 : 0≤s) (d low bits : Nat)
    (few : T.length<2^bits)
    (a : β→(h : {h // h∈H})→Nat)
    (width : ∀ t∈T,∀ h,(a t h:Rat)*s≤1/2)
    (limits : ∀ t∈T,∀ h j,w t h j≤a t h)
    (drift : ∀ t∈T,4*s*(B.fixedDrift (w t) (x t))+1≤(d:Rat))
    (rise : 1≤(low:Rat)*s) (safe : ∀ t∈T,low*(d+bits)≤cap t) :
    ∃ L,∃ paid : PinSample.Joint B.stock L,
      (∀ t∈T,PinSample.fibreSum ((B.fixedScores (w t) (x t)).map Prod.snd) L<cap t) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) := by
  let test (t : β) (L : List (List B.Copy)) :=
    decide (cap t≤PinSample.fibreSum ((B.fixedScores (w t) (x t)).map Prod.snd) L)
  let q : Rat := ((2:Rat)^bits)⁻¹
  have rare (t : β) (ht : t∈T) :
      PinSample.jointMean B.stock (fun L => indicator (test t L))≤q := by
    let U := B.fixedScores (w t) (x t)
    have small (f : PinSample.FibreScore B.Copy) (m : f∈U) (L : List B.Copy) (good : f.1.Legal L) :
        (f.2 L:Rat)*s≤1/2 := by
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
      have used := B.fixed_credit_width h (w t h) (x t) L good (a t h) (limits t ht h)
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr used) s0)
        (width t ht h)
    have bound := PinSample.joint_dyadic_tail U s s0 d low bits (cap t) small
      (by rw [B.fixed_drift]; exact drift t ht) rise (safe t ht)
    rw [B.fixed_stock] at bound
    change (2:Rat)^bits*PinSample.jointMean B.stock (fun L => indicator (test t L))≤1 at bound
    have positive : 0<(2:Rat)^bits := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_left _ positive
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt positive)]
    exact bound
  have few' : (T.length:Rat)*q<1 := by
    have pos : 0<(2:Rat)^bits := Rat.pow_pos (by decide)
    have l := Rat.natCast_lt_natCast.mpr few
    rw [Rat.natCast_pow] at l
    change (T.length:Rat)<(2:Rat)^bits at l
    have e := Rat.mul_lt_mul_of_pos_right l (Rat.inv_pos.mpr pos)
    simpa only [q,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)] using e
  obtain ⟨L,paid,all⟩ := PinSample.joint_choose B.stock T test rare few'
  refine ⟨L,paid,?_,?_⟩
  · intro t h
    have c := all t h
    unfold test at c
    exact Nat.lt_of_not_le (of_decide_eq_false c)
  · exact B.allocated_provenance paid

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
