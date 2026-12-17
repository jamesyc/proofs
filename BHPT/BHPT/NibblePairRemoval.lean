module
public import BHPT.NibblePotential

@[expose] public section

namespace BHPT.Nibble

open Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem two_bits (a b : Bool) :
    indicator (!a && !b) = 1-indicator a-indicator b+indicator (a&&b) := by
  cases a <;> cases b <;> simp [indicator] <;> grind

/-- The exclusion estimate used for the quadratic and higher terms of
one-round test drift. The cross term is the genuine common experiment's
joint survival, not a separate independent second sampling. -/
theorem two_removals (S : State G) {x y : Fin v} (ne : x≠y)
    (ax : S.active x=true) (ay : S.active y=true)
    (mark : Fin m→Rat) (s b : Rat) (sp : 0<s) (b0 : 0≤b)
    (valid : ∀ e, 0≤mark e ∧ mark e≤1)
    (rx : ((markedPositions S [x]).map mark).sum≤1-s)
    (ry : ((markedPositions S [y]).map mark).sum≤1-s)
    (joint : pairMass (List.finRange m) (addressIncidence S) mark x y≤b) :
    expectation (roundLaw S mark s) (addresses v m) (fun ω =>
      indicator (!(liveAfter S x ω) && !(liveAfter S y ω))) ≤ (1-s)*(1-s)+8*b := by
  let p := roundLaw S mark s
  let L := addresses v m
  have px : expectation p L (fun ω => indicator (liveAfter S x ω))=s :=
    survivor_exact S mark s x ax sp (calibrate_from_sum S mark s x valid rx)
  have py : expectation p L (fun ω => indicator (liveAfter S y ω))=s :=
    survivor_exact S mark s y ay sp (calibrate_from_sum S mark s y valid ry)
  have sm : pairMass (List.finRange m) (addressIncidence S) mark y x =
      pairMass (List.finRange m) (addressIncidence S) mark x y := by
    unfold pairMass
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    by_cases h : addressIncidence S x e=true <;> by_cases k : addressIncidence S y e=true <;>
      simp [h,k,ne,Ne.symm ne]
  have ent : ∀ z∈[x,y], S.active z=true := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact ax
    · exact ay
  have rws : ∀ z∈[x,y], ((markedPositions S [z]).map mark).sum≤1-s := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact rx
    · exact ry
  have pair : ∀ a∈[x,y],∀ c∈[x,y],a≠c →
      pairMass (List.finRange m) (addressIncidence S) mark a c≤b := by
    intro a ha c hc h
    simp at ha hc
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
    · exact False.elim (h rfl)
    · exact joint
    · exact sm.symm ▸ joint
    · exact False.elim (h rfl)
  have pj := calibrated_joint_survival S [x,y] (by simp [ne]) ent mark s b sp b0 valid rws pair
  have jej : (fun ω => indicator ([x,y].all
      (remaining S (fun e => ω (.inl e)) (fun u => ω (.inr u))))) =
      (fun ω => indicator (liveAfter S x ω && liveAfter S y ω)) := by
    funext ω
    simp [liveAfter]
  have pj' : expectation p L (fun ω => indicator (liveAfter S x ω && liveAfter S y ω))-s*s≤8*b := by
    have pp := pj.2
    rw [jej] at pp
    simp [Rat.pow_succ] at pp
    change expectation p L (fun ω => indicator (liveAfter S x ω && liveAfter S y ω))-s*s≤2*2*2*b at pp
    grind
  have e : (fun ω => indicator (!(liveAfter S x ω) && !(liveAfter S y ω))) =
      (fun ω => 1 - indicator (liveAfter S x ω) - indicator (liveAfter S y ω) +
        indicator (liveAfter S x ω && liveAfter S y ω)) := funext fun ω => two_bits .. 
  rw [e,exp_add,expectation_sub,expectation_sub,exp_const]
  change 1-expectation p L (fun ω => indicator (liveAfter S x ω)) -
    expectation p L (fun ω => indicator (liveAfter S y ω)) + _ ≤ _
  rw [px,py]
  grind

end BHPT.Nibble
