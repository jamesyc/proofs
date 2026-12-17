module
public import BHPT.AtomPinSetSum

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble TerminalMoments
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}

namespace FrozenHubCopies
variable {M : HubPlacement v g→Fin v→Bool} (B : FrozenHubCopies H M)

/-- Exponential small-set catalogue, polynomial forecast cost:
only fixed-host conditional means are needed before the draw. -/
theorem choose_set_credits {β : Type} (T : List β) (w : β→SourceWeights H)
    (Y : β→List (Fin v)) (cap : β→Nat) (s : Rat) (s0 : 0≤s)
    (budget low bits : Nat) (few : T.length<2^bits)
    (distinct : ∀ t∈T,(Y t).Nodup)
    (width : ∀ t∈T,∀ h,(Series (w t h):Rat)*s≤1/2)
    (drift : ∀ t∈T,4*s*((Y t).map (B.fixedDrift (w t))).sum+1≤(budget:Rat))
    (rise : 1≤(low:Rat)*s) (safe : ∀ t∈T,low*(budget+bits)≤cap t) :
    ∃ used,∃ L : PinSample.Joint B.stock used,
      (∀ t∈T,PinSample.fibreSum ((B.setScores (w t) (Y t)).map Prod.snd) used<cap t) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation L).assigned h j=B.copyName k) := by
  let check (t : β) (U : List (List B.Copy)) :=
    decide (cap t≤PinSample.fibreSum ((B.setScores (w t) (Y t)).map Prod.snd) U)
  let q : Rat := ((2:Rat)^bits)⁻¹
  have rare (t : β) (ht : t∈T) :
      PinSample.jointMean B.stock (fun L => indicator (check t L))≤q := by
    let S := B.setScores (w t) (Y t)
    have small (f : PinSample.FibreScore B.Copy) (m : f∈S) (L : List B.Copy) (_good : f.1.Legal L) :
        (f.2 L:Rat)*s≤1/2 := by
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
      have used := B.weighted_value_width h (w t h) (fixedSetValue (Y t)) 1 L (by
        intro j
        unfold fixedSetValue
        split <;> omega)
      rw [Nat.one_mul] at used
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr used) s0)
        (width t ht h)
    have bound := PinSample.joint_dyadic_tail S s s0 budget low bits (cap t) small
      (by rw [B.set_drift_exact _ _ (distinct t ht)]; exact drift t ht) rise (safe t ht)
    rw [B.set_stock] at bound
    change (2:Rat)^bits*PinSample.jointMean B.stock (fun L => indicator (check t L))≤1 at bound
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
  obtain ⟨used,paid,all⟩ := PinSample.joint_choose B.stock T check rare few'
  refine ⟨used,paid,?_,B.allocated_provenance paid⟩
  intro t ht
  exact Nat.lt_of_not_le (of_decide_eq_false (all t ht))

end FrozenHubCopies

namespace BulkHubOffer
variable (A : BulkHubOffer P H)

/-- Use just a row-by-host catalogue on the common tape, then
take one actual ordered allocation that works for the entire
separate set catalogue. The sets do not cause additional raw
color/merge tests. -/
theorem choose_sets_from_tape {β : Type} (R : List β)
    (w : β→FrozenHubCopies.SourceWeights H) (T : List (β×List (Fin v)))
    (rowMem : ∀ t∈T,t.1∈R) (cap : (β×List (Fin v))→Nat) (tag : Fin c)
    (Q : Nat) (floor : ∀ h∈H,v≤Q*h.pins)
    (L : Rat) (L0 : 0≤L) (bound : ∀ t,∀ h∈H,Box ((w t).rowMass h) (L*(v:Rat)))
    (D : Nat) (degree : ∀ x,(rosterIncidence H x).length≤D)
    (p : Rat) (keep : P.keepRate=fun _ => p) (p0 : 0≤p) (p1 : p≤1)
    (δ e : Rat) (e0 : 0≤e)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (quota : ∀ h∈H,h.pins≤P.bank.selectedHubCount P.rounds d k (rosterHubTest h) ω)
    (receipt : ∀ r∈R,∀ x,let C :=
      (A.weightColumn (w r) Q floor L L0 (bound r)).column A.order A.unique D degree tag x
      Box (scoreOf (C.late P d k ω) σ-C.Estimate P) (3*δ+C.cost P*e))
    (s : Rat) (s0 : 0≤s) (budget low bits : Nat) (few : T.length<2^bits)
    (distinct : ∀ t∈T,t.2.Nodup) (width : ∀ r∈R,∀ h,(Series (w r h):Rat)*s≤1/2)
    (mass : ∀ t∈T,4*s*((t.2.length:Rat)*((v:Rat)*(3*δ)+(1+e)*(A.price*(H.map (w t.1).rowMass).sum)))+1≤(budget:Rat))
    (rise : 1≤(low:Rat)*s) (safe : ∀ t∈T,low*(budget+bits)≤cap t) :
    let B := A.frozen d k ω quota
    ∃ used,∃ alloc : PinSample.Joint B.stock used,
      (∀ t∈T,PinSample.fibreSum ((B.setScores (w t.1) t.2).map Prod.snd) used<cap t) ∧
      (∀ h j,∃ c∈nativeHubSelectedCopies P.bank P.rounds d k ω h.val,
        (B.allocation alloc).assigned h j=B.copyName c) := by
  intro B
  apply B.choose_set_credits T (w ∘ Prod.fst) Prod.snd cap s s0 budget low bits few distinct
    (fun t ht h => width t.1 (rowMem t ht) h) _ rise safe
  intro t ht
  have b := rat_sum_map_le t.2 (B.fixedDrift (w t.1))
      (fun _ => (v:Rat)*(3*δ)+(1+e)*(A.price*(H.map (w t.1).rowMass).sum))
    (fun x _ => A.drift_from_actual_tape (w t.1) Q floor L L0 (bound t.1) D degree tag x
      p keep p0 p1 δ e e0 d k ω σ quota (receipt t.1 (rowMem t ht) x))
  rw [rat_sum_const] at b
  exact Rat.le_trans (rat_add_le (Rat.mul_le_mul_of_nonneg_left b
    (Rat.mul_nonneg (by decide : (0:Rat)≤4) s0)) Rat.le_refl) (mass t ht)

end BulkHubOffer
end BHPT.AtomPrep.PinMerge
