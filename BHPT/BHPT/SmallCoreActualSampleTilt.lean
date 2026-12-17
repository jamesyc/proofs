module
public import BHPT.SmallCoreTinyNativeRows

@[expose] public section

/-! Sample compensation from the actual integer sample register.
The zero-sum tilt identity follows from the original task count in
each cell and the single native sample trace. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
open SafePairs MaskCoins MaskCoins.Wide MaskCoins.GlobalPools
open MaskCoins.GlobalPools.CyclicCells LoadCaps
open Chronology (Ledger Task options ready next Trace)
variable {F : Family b} {r : Nat}

def poolUsage (S : Ledger F r) (bucket : Fin r) (j : Fin 21) : Nat :=
  mass (List.finRange (cellSize b j)) (fun x => S.usage bucket (location b j x))

theorem point_payment (a : Fin b) (v : Nat) (j : Fin 21) :
    mass (List.finRange (cellSize b j)) (fun u => if location b j u=a then v else 0)=
      if label a=j then v else 0 := by
  by_cases e : label a=j
  · obtain ⟨u,h⟩ := label_location b j a e
    rw [←h] at *
    have simple : (fun x : Fin (cellSize b j) => if location b j x=location b j u then v else 0)=
        (fun x => if x∈[u] then v else 0) := by
      funext x
      have eq : location b j x=location b j u↔x=u :=
        ⟨location_injective b j,fun h => congrArg _ h⟩
      simp only [eq,List.mem_singleton]
    rw [simple,RegularGreedy.indicator_mass [u] (by simp),List.length_singleton,Nat.mul_one,ite_eq_left (location_label b j u)]
  · rw [ite_eq_right e]
    have zero : (fun u : Fin (cellSize b j) => if location b j u=a then v else 0)=fun _ => 0 := by
      funext u
      have not : location b j u≠a := by
        intro h
        exact e (h ▸ location_label b j u)
      simp [not]
    rw [zero,mass_const,Nat.zero_mul]

theorem pool_step (P : SampleFactorial.PoolLayout b 21) (same : P.poolOf=label)
    (mode : Mode b) (S : Ledger F r) (t : Task F 21 r) (pay : ready P mode S t)
    (a : {x // x∈options P mode S t}) (i : Fin r) (j : Fin 21) :
    poolUsage (next P mode S t pay a) i j=poolUsage S i j+
      (if t.read.pool=j then t.increment i else 0) := by
  change mass (List.finRange (cellSize b j))
      (fun x => S.usage i (location b j x)+(if location b j x=a.val then t.increment i else 0)) =_
  rw [mass_add,point_payment]
  have h := Chronology.option_in_mask P mode S t a.val a.property
  simp only [SampleFactorial.PoolLayout.allows,Bool.and_eq_true,decide_eq_true_eq] at h
  have located := h.1
  rw [same] at located
  rw [located]
  rfl

theorem sample_pool_charge {P : SampleFactorial.PoolLayout b 21} (same : P.poolOf=label)
    {mode : Mode b} {S E : Ledger F r} {T : List (Task F 21 r)} {tr : List (Fin b)}
    (D : Trace P mode S T tr E) (i : Fin r) (j : Fin 21) :
    poolUsage E i j=poolUsage S i j+mass T (fun t => if t.read.pool=j then t.increment i else 0) := by
  induction D with
  | done => simp [mass]
  | step S t T okay x tr E rest ih =>
    rw [ih,pool_step P same mode S t okay x i j]
    simp only [mass,List.map_cons,List.sum_cons,Nat.add_assoc]

def sampledLoad (scale : Nat) (E : Ledger F r) (i : Fin r) (j : Fin 21) (x : Fin (cellSize b j)) : Rat :=
  (E.usage i (location b j x):Rat)/(scale:Rat)

def sampledMean (scale : Nat) (T : List (Task F 21 r)) (i : Fin r) (j : Fin 21) : Rat :=
  ((mass T (fun t => if t.read.pool=j then t.increment i else 0):Nat):Rat)/
    ((scale:Rat)*(cellSize b j:Rat))

theorem rowMass_nat (L : List α) (f : α→Nat) : rowMass L (fun x => (f x:Rat))=(mass L f:Rat) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change (f x:Rat)+rowMass L (fun x => (f x:Rat))=((f x+mass L f:Nat):Rat)
    rw [ih,Rat.natCast_add]

theorem sample_load_total {P : SampleFactorial.PoolLayout b 21} (same : P.poolOf=label)
    {mode : Mode b} {S E : Ledger F r} {T : List (Task F 21 r)} {tr : List (Fin b)}
    (D : Trace P mode S T tr E) (scale : Nat) (i : Fin r) (j : Fin 21)
    (start : ∀ x,S.usage i x=0) :
    rowMass (List.finRange (cellSize b j)) (sampledLoad scale E i j)=
      ((mass T (fun t => if t.read.pool=j then t.increment i else 0):Nat):Rat)/(scale:Rat) := by
  unfold sampledLoad
  have e (u : Fin (cellSize b j)) :
      (E.usage i (location b j u):Rat)/(scale:Rat)=(scale:Rat)⁻¹*(E.usage i (location b j u):Rat) := by
    rw [Rat.div_def,Rat.mul_comm]
  rw [rowMass_congr _ _ _ (fun u _ => e u),rowMass_scale,rowMass_nat]
  change (scale:Rat)⁻¹*(poolUsage E i j:Rat)=_
  have z : poolUsage S i j=0 := by
    unfold poolUsage
    simp only [start,mass_const,Nat.zero_mul]
  rw [sample_pool_charge same D i j,z,Nat.zero_add,Rat.div_def,Rat.mul_comm]

theorem sample_scale_sum {P : SampleFactorial.PoolLayout b 21} (same : P.poolOf=label)
    {mode : Mode b} {S E : Ledger F r} {T : List (Task F 21 r)} {tr : List (Fin b)}
    (D : Trace P mode S T tr E) (scale : Nat) (i : Fin r) (j : Fin 21)
    (q0 : 0<cellSize b j) (start : ∀ x,S.usage i x=0) :
    rowMass (List.finRange (cellSize b j)) (sampledLoad scale E i j)=
      sampledMean scale T i j*(cellSize b j:Rat) := by
  rw [sample_load_total same D scale i j start]
  unfold sampledMean
  have r := Rat.natCast_pos.mpr q0
  simp only [Rat.div_def,Rat.inv_mul_rev]
  have h := Rat.inv_mul_cancel _ (Rat.ne_of_gt r)
  grind

def sampleAdjust (scale : Nat) (E : Ledger F r) (T : List (Task F 21 r)) (i : Fin r) (j : Fin 21)
    (x : Fin (cellSize b j)) : Rat :=
  sampledLoad scale E i j x-sampledMean scale T i j

theorem sample_adjust_zero {P : SampleFactorial.PoolLayout b 21} (same : P.poolOf=label)
    {mode : Mode b} {S E : Ledger F r} {T : List (Task F 21 r)} {tr : List (Fin b)}
    (D : Trace P mode S T tr E) (scale : Nat) (i : Fin r) (j : Fin 21)
    (q0 : 0<cellSize b j) (start : ∀ x,S.usage i x=0) :
    rowMass (List.finRange (cellSize b j)) (sampleAdjust scale E T i j)=0 := by
  unfold sampleAdjust
  simp only [Rat.sub_eq_add_neg,rowMass_add,rowMass_const,List.length_finRange]
  rw [sample_scale_sum same D scale i j q0 start]
  grind

theorem sample_adjust_band {P : SampleFactorial.PoolLayout b 21} (same : P.poolOf=label)
    {mode : Mode b} {S E : Ledger F r} {T : List (Task F 21 r)} {tr : List (Fin b)}
    (D : Trace P mode S T tr E) (scale : Nat) (scale0 : 0<scale) (i : Fin r) (j : Fin 21)
    (q0 : 0<cellSize b j) (start : ∀ x,S.usage i x=0)
    (cap : ∀ x,sampledLoad scale E i j x≤(11:Rat)/1000) (x : Fin (cellSize b j)) :
    -((11:Rat)/1000)≤sampleAdjust scale E T i j x ∧ sampleAdjust scale E T i j x≤(11:Rat)/1000 := by
  have lo (u : Fin (cellSize b j)) : 0≤sampledLoad scale E i j u :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr scale0)))
  let L := List.finRange (cellSize b j)
  have lower := rowMass_le L (fun _ => 0) (sampledLoad scale E i j) (fun x _ => lo x)
  have upper := rowMass_le L (sampledLoad scale E i j) (fun _ => (11:Rat)/1000) (fun x _ => cap x)
  rw [rowMass_const,Rat.zero_mul,sample_scale_sum same D scale i j q0 start] at lower
  rw [rowMass_const,List.length_finRange,sample_scale_sum same D scale i j q0 start] at upper
  have k : (0:Rat)<(cellSize b j:Rat) := Rat.natCast_pos.mpr q0
  have a : 0≤sampledMean scale T i j := by
    apply Rat.le_of_mul_le_mul_right _ k
    simpa only [Rat.zero_mul] using lower
  have e : sampledMean scale T i j≤(11:Rat)/1000 := Rat.le_of_mul_le_mul_right upper k
  have cu := cap x
  have cl := lo x
  unfold sampleAdjust
  constructor <;> grind

def actualTiltFamily {P : SampleFactorial.PoolLayout b 21} (same : P.poolOf=label)
    {mode : Mode b} {S E : Ledger F r} {T : List (Task F 21 r)} {tr : List (Fin b)}
    (D : Trace P mode S T tr E) (scale : Nat) (scale0 : 0<scale) (i : Fin r)
    (large : 462≤b) (start : ∀ x,S.usage i x=0)
    (cap : ∀ j x,sampledLoad scale E i j x≤(11:Rat)/1000)
    (μ : Fin 21→Rat) (ordinary : ∀ j,(92:Rat)/100≤μ j) : TiltFamily b :=
  fun j => (by
    have μ0 : 0<μ j := by
      have h := ordinary j
      have g : (0:Rat)<92/100 := by decide +kernel
      grind
    have loads (x : Fin (cellSize b j)) :
        -((11:Rat)/1000*1)≤sampleAdjust scale E T i j x ∧
          sampleAdjust scale E T i j x≤(11:Rat)/1000*1 := by
      simpa only [Rat.mul_one] using sample_adjust_band same D scale scale0 i j
        (cell_pos b large j) start (cap j) x
    exact Tilt.compensated (sampleAdjust scale E T i j) (μ j) 1 μ0
      (by simpa only [Rat.mul_one] using ordinary j)
      (sample_adjust_zero same D scale i j (cell_pos b large j) start) loads)

end BHPT.SmallCore.BlockEligibility.Weighted.Hybrid.TinyTape
