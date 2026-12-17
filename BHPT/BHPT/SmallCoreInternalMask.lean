module
public import BHPT.SmallCoreInternalCells

@[expose] public section

/-! In the tiny regime the actual paid cross-mask bound rules out
every exceptional arc, because nonowner guest core images lie in
their own original shared physical mask. -/
namespace BHPT.SmallCore.BlockEligibility.Internal
open SafePairs Weighted.Hybrid.TinyTape
open Chronology (Ledger Task Trace)
variable {F : Family b} {p r : Nat}
variable {P : SampleFactorial.PoolLayout b p} {mode : Mode b}
  {S E : Ledger F r} {T : List (Task F p r)} {tr : List (Fin b)}

theorem trace_membership (D : Trace P mode S T tr E) (ordinary : Fin b→Prop)
    (initial : ∀ i,ordinary i→∀ x∈S.block.occupied i,P.mask i x=true) :
    ∀ i,ordinary i→∀ x∈E.block.occupied i,P.mask i x=true := by
  induction D with
  | done => exact initial
  | step N t L okay u tr E rest ih =>
    apply ih
    intro i oi x hx
    let step := (Chronology.one P mode N t okay u).recorded
    have eq : (Chronology.next P mode N t okay u).block=step.next := rfl
    rw [eq] at hx
    by_cases guest : i=t.read.guest
    · subst i
      rw [step.occupied_here] at hx
      rcases List.mem_cons.mp hx with same | prev
      · subst x
        have a := Chronology.option_in_mask P mode N t u.val u.property
        simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true] at a
        exact a.2
      · exact initial t.read.guest oi x prev
    · change x∈step.next.occupied i at hx
      rw [step.occupied_away i guest] at hx
      exact initial i oi x hx

noncomputable def blockedCoreWeight (E : Ledger F r) (x y : Fin b)
    (T : List (Task F p r)) (tr : List (Fin b)) : Rat :=
  rowMass (T.zip tr) (fun e =>
    if e.2=x ∧ y∈E.block.occupied e.1.read.guest then e.1.read.weight else 0)

theorem blocked_core_weight_le (D : Trace P mode S T tr E) (ordinary : Fin b→Prop)
    (initial : ∀ i,ordinary i→∀ x∈S.block.occupied i,P.mask i x=true)
    (readKind : ∀ t∈T,t.read.weight≠0→ordinary t.read.guest) (x y : Fin b) :
    blockedCoreWeight E x y T tr≤pairedWeight P x y T tr := by
  classical
  unfold blockedCoreWeight pairedWeight
  apply rowMass_le
  intro e he
  obtain ⟨t,z⟩ := e
  have hm := List.of_mem_zip he
  dsimp only []
  by_cases x0 : z=x
  · by_cases old : y∈E.block.occupied t.read.guest
    · by_cases zero : t.read.weight=0
      · simp [zero]
      · have mask := trace_membership D ordinary initial t.read.guest (readKind t hm.1 zero) y old
        simp [x0,old,mask]
    · cases P.mask t.read.guest y <;> simp [x0,old,t.read.weight0]
  · simp [x0]

theorem tiny_no_exceptional (D : Trace P mode S T tr E) (ordinary : Fin b→Prop)
    (initial : ∀ i,ordinary i→∀ x∈S.block.occupied i,P.mask i x=true)
    (readKind : ∀ t∈T,t.read.weight≠0→ordinary t.read.guest) (x y : Fin b) (z : Rat)
    (zSmall : z≤(1:Rat)/100)
    (cross : pairedWeight P x y T tr≤(3:Rat)/1000+z) :
    blockedCoreWeight E x y T tr<(1:Rat)/10 := by
  have h := blocked_core_weight_le D ordinary initial readKind x y
  grind

end BHPT.SmallCore.BlockEligibility.Internal
