module
public import BHPT.TerminalMarkBudget
public import BHPT.AtomBulkOuterHook

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.MarkedSlotColumn
open Coins Nibble PinColor Binary
variable {v g c : Nat} (C : MarkedSlotColumn v g c) (P : BulkPaint v g c)

private theorem late_mean (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) :
    expectation (colorTapeProb P.stock) (colorTapeAddresses P.stock (allNativePorts v g))
      (scoreOf (C.late P d k ω))=scoreOf (C.middle P d k) ω := by
  unfold scoreOf late middle
  rw [List.map_map,expectation_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let w := C.color i
  let K := colorTapeAddresses P.stock (allNativePorts v g)
  let p := colorTapeProb P.stock
  change expectation p K (fun σ => if k (C.mark i) then 0 else C.weight i*(BulkWire.late P d k ω w).eval σ)=
    (if k (C.mark i) then 0 else C.weight i*(BulkWire.middle P d k w).eval ω)
  cases k (C.mark i)
  · simp only [Bool.false_eq_true,ite_false,exp_scale]
    exact congrArg (C.weight i*·) (BulkWire.late_mean P d k ω w)
  · simp only [ite_true,exp_const]

def activeCount (k : BulkKeep v g) : Nat :=
  ((List.finRange g).filter fun i => !(k (C.mark i))).length

private theorem conditional_merge_loss (d : Nat) (k : BulkKeep v g) (s lo e : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds) :
    Box (expectation (planProb s) (planAddresses (bulkPlanSize P k) P.rounds)
      (scoreOf (C.middle P d k))-scoreOf (C.outer P) k)
      ((C.activeCount k:Rat)*(C.cap*e)) := by
  let F := fun i : Fin g => C.weight i*BulkWire.midMean P d k s (C.color i)
  let G := fun i : Fin g => C.weight i*(BulkWire.early P (C.color i)).eval k
  let L := (List.finRange g).filter (fun i => !(k (C.mark i)))
  have hit (i : Fin g) (_ : i∈L) : Box (F i-G i) (C.cap*e) := by
    have l := (C.bounded i).mul
      (BulkWire.midMean_close P d k s lo e s0 s1 lo0 low e0 gain (C.color i))
    have e : F i-G i=C.weight i*(BulkWire.midMean P d k s (C.color i)-
        (BulkWire.early P (C.color i)).eval k) := by unfold F G; grind
    rwa [e]
  have m := sum_box L _ (fun _ => C.cap*e) hit
  rw [rat_sum_map_sub,rat_sum_const] at m
  have middleEq :
      expectation (planProb s) (planAddresses (bulkPlanSize P k) P.rounds)
        (scoreOf (C.middle P d k))=(L.map F).sum := by
    unfold scoreOf middle
    simp only [List.map_map]
    rw [expectation_sum,sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change expectation _ _ (fun ω => if k (C.mark i) then 0 else
      C.weight i*(BulkWire.middle P d k (C.color i)).eval ω)=_
    cases k (C.mark i) <;> simp [F,BulkWire.midMean,exp_scale,exp_const]
  have outerEq : scoreOf (C.outer P) k=(L.map G).sum := by
    unfold scoreOf outer
    rw [List.map_map,sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (if k (C.mark i) then 0 else C.weight i*(BulkWire.early P (C.color i)).eval k)=_
    cases k (C.mark i) <;> simp [G]
  rw [middleEq,outerEq]
  exact m

/-- Three empirical receipts from the single common draw yield the
measured native marked census. Only the truly marked guests pay
the merge's conditional forecast loss. -/
theorem on_sample (d : Nat) (k : BulkKeep v g) (s lo e δ : Rat)
    (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^P.rounds:Nat):Rat)*lo^P.rounds)
    (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    (outer : GoodRead (allNativePorts v g) P.keepRate δ k (C.outer P))
    (middle : GoodRead (planAddresses (bulkPlanSize P k) P.rounds) (planProb s) δ ω (C.middle P d k))
    (late : GoodRead (colorTapeAddresses P.stock (allNativePorts v g))
      (colorTapeProb P.stock) δ σ (C.late P d k ω)) :
    Box (scoreOf (C.late P d k ω) σ-
      expectation P.keepRate (allNativePorts v g) (scoreOf (C.outer P)))
      (3*δ+(C.activeCount k:Rat)*(C.cap*e)) := by
  unfold GoodRead at outer middle late
  rw [C.late_mean P d k ω] at late
  have mid := C.conditional_merge_loss P d k s lo e s0 s1 lo0 low e0 gain
  have all := ((late.add middle).add mid).add outer
  exact ⟨by have q := all.1; grind,by have q := all.2; grind⟩

end BHPT.AtomPrep.PinMerge.MarkedSlotColumn

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    (J : TipBook R A n) (T : SColorTargets B C)

/-- On the chosen shared tape the measured ordinary marked census
pays the structured ordinary part of the original leaf-parent goal.
The value here is the real post-merge, post-color column, not an
annealed expectation. Matching the new anchors and paying their
remaining incidences is a separate step. -/
theorem s_ordinary_marked_sample
    (m d : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (y z : Fin v) (away : z≠y) (f : D.LeafID→Rat) (bound : ∀ u,Box (f u) 1)
    (s lo e δ : Rat) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (e0 : 0≤e)
    (gain : 1-e≤((2^m:Nat):Rat)*lo^m)
    (k : BulkKeep v g) (ω : PlanAddress (B.prepared m k).colored.length→Bool)
    (σ : BulkTape v g 5) :
    let P := T.bulkPaint m scale protect
    let k0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
    let col := J.ordinaryMarkedColumn P y z away SColorScale.ink.ordinarySlot
      f (C.κ/20) k0 (ordinary_color_floor T m scale protect y) bound
    GoodRead (allNativePorts v g) P.keepRate δ k (col.outer P) →
    GoodRead (planAddresses (bulkPlanSize P k) P.rounds) (planProb s) δ ω (col.middle P d k) →
    GoodRead (colorTapeAddresses P.stock (allNativePorts v g)) (colorTapeProb P.stock) δ σ (col.late P d k ω) →
    Box (scoreOf (col.late P d k ω) σ-J.goal (column (D:=D) y
      (fun u => if J.ordinaryOwner u then f u else 0) (fun _ => C.ρ))/(v:Rat))
        (3*δ+(col.activeCount k:Rat)*(col.cap*e)) := by
  intro P k0 col outer middle late
  have kp : P.keepRate=shoreKeep (1-C.ρ) (1-C.ρ) := by
    funext u
    cases u <;> rfl
  have same : (fun _ : NativePort v g => 1-C.ρ)=shoreKeep (1-C.ρ) (1-C.ρ) := kp
  have pv i : (P.stock (guestSlotPort i y)).protMass=1-shoreKeep (1-C.ρ) (1-C.ρ) (guestSlotPort i y) := rfl
  have iv i : (P.stock (guestSlotPort i y)).idealVacant=
      nativeDyadicVacancyShore B m (1-C.ρ) (1-C.ρ) (guestSlotPort i y) := by
    change nativeDyadicVacancy B m (1-C.ρ) (guestSlotPort i y)=_
    unfold nativeDyadicVacancy nativeDyadicVacancyShore
    rw [same]
  have main := col.on_sample P d k s lo e δ s0 s1 lo0 low e0 gain ω σ outer middle late
  have mean := J.ordinary_marked_column_mean P y z away SColorScale.ink.ordinarySlot f (C.κ/20) k0
    (ordinary_color_floor T m scale protect y) bound (1-C.ρ) (1-C.ρ) kp pv iv
  change expectation P.keepRate (allNativePorts v g) (scoreOf (col.outer P))=_ at mean
  rw [mean] at main
  have eq : (1:Rat)-(1-C.ρ)=C.ρ := by grind
  simpa only [eq] using main

end BHPT.AtomPrep.AtomDecomposition.TipBook
