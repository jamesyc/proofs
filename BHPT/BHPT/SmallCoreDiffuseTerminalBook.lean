module
public import BHPT.SmallCoreDiffuseAccepted
public import BHPT.SmallCoreGreedyCell

@[expose] public section

/-! A deterministic suffix of the *actual* unshuffled post schedule,
chosen before the mask is sampled. Grouping by original guest gives
a legal additional column of the same checked mask. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21) (tag : Bool)

noncomputable def flag : Task F 21 3→Bool := if tag then A.ordinaryFlag else A.otherFlag

noncomputable def charged (j : Fin 21) (s : Task F 21 3) : Bool :=
  A.flag tag s && A.goodFlagNative s && decide (s.read.pool=j)

noncomputable def cost (j : Fin 21) (s : Task F 21 3) : Nat :=
  if A.charged tag j s then tipCount (F s.read.guest) s.original else 0

theorem cost_le (j : Fin 21) (s : Task F 21 3) :
    A.cost tag j s≤tipCount (F s.read.guest) s.original := by unfold cost; split <;> omega

def precision (R : Nat) : Rat := (R:Rat)⁻¹

theorem precision_pos (big : 1000000≤R) : 0<precision R :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))

theorem cost_max (s : BlockStock F ρ T R) (small : ρ≤precision R)
    (j : Fin 21) (u : Task F 21 3) (um : u∈A.postTasks ip) :
    (A.cost tag j u:Rat)≤2*precision R*exactMean F := by
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr (A.cost_le tag _ _))
  obtain ⟨i,v,vm,rfl⟩ := (A.post_task_iff ip _).mp um
  have tip := s.tip i v ((order_iff _ _ _ _).mp ((A.later_site i v).mp vm).1).1
  apply Rat.le_trans tip
  exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left small (by decide +kernel))
    (Rat.le_of_lt s.t0)

theorem suffix_split {α : Type} (L : List α) (w : α→Nat) (m : Rat) (m0 : 0<m) :
    ∃ k : Nat,(k=0 ∨ m≤(mass (L.drop k) w:Rat)) ∧
      ∀ a : Rat,0≤a→(∀ i∈L,(w i:Rat)≤a)→(mass (L.drop k) w:Rat)≤m+a := by
  induction L with
  | nil =>
    refine ⟨0,.inl rfl,fun a a0 _ => ?_⟩
    change ((0:Nat):Rat)≤_
    simpa using Rat.add_nonneg (Rat.le_of_lt m0) a0
  | cons x L ih =>
    by_cases low : (mass L w:Rat)<m
    · refine ⟨0,.inl rfl,fun a _ cap => ?_⟩
      change ((w x+mass L w:Nat):Rat)≤_
      rw [Rat.natCast_add,Rat.add_comm]
      have h := cap x List.mem_cons_self; grind
    · obtain ⟨k,first,tail⟩ := ih
      refine ⟨k+1,.inr ?_,fun a a0 cap => tail a a0 (fun i im => cap _ (List.mem_cons_of_mem _ im))⟩
      rcases first with rfl|yes
      · exact Rat.not_lt.mp low
      · exact yes

def target (F : Family b) (R : Nat) (j : Fin 21) : Rat := precision R*(cellSize b j:Rat)*exactMean F

theorem splits (s : BlockStock F ρ T R) (j : Fin 21) :
    ∃ k : Nat,(k=0 ∨ target F R j≤(mass ((A.postTasks ip).drop k) (A.cost tag j):Rat)) ∧
      ∀ a : Rat,0≤a→(∀ i∈A.postTasks ip,(A.cost tag j i:Rat)≤a)→
        (mass ((A.postTasks ip).drop k) (A.cost tag j):Rat)≤target F R j+a :=
  suffix_split _ _ _ (Rat.mul_pos (Rat.mul_pos (precision_pos s.big)
    (Rat.natCast_pos.mpr (cell_pos _ (by have h := s.large; omega) _))) s.t0)

noncomputable def stopAt (s : BlockStock F ρ T R) (j : Fin 21) : Nat :=
  Classical.choose (A.splits ip tag s j)
noncomputable def lastTasks (s : BlockStock F ρ T R) (j : Fin 21) :=
  (A.postTasks ip).drop (A.stopAt ip tag s j)

theorem last_cost (s : BlockStock F ρ T R) (small : ρ≤precision R) (j : Fin 21) :
    (A.stopAt ip tag s j=0 ∨ target F R j≤(mass (A.lastTasks ip tag s j) (A.cost tag j):Rat)) ∧
      (mass (A.lastTasks ip tag s j) (A.cost tag j):Rat)≤2*precision R*(cellSize b j:Rat)*exactMean F := by
  obtain ⟨first,cap⟩ := Classical.choose_spec (A.splits ip tag s j)
  have bound := cap _ (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (precision_pos s.big))) (Rat.le_of_lt s.t0)) (A.cost_max ip tag s small j)
  have size : 2≤cellSize b j := by
    have hh := s.large
    have h := cell_balanced b (by omega) j
    omega
  have fee := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) (Rat.le_of_lt s.t0)
  rw [Rat.natCast_ofNat] at fee
  have step := Rat.mul_le_mul_of_nonneg_left fee (Rat.le_of_lt (precision_pos s.big))
  exact ⟨first,Rat.le_trans bound (by unfold target; grind)⟩

noncomputable def batch (j : Fin 21) (L : List (Task F 21 3)) (i : Fin b) : Rat :=
  rowMass L (fun u => if u.read.guest=i then (A.cost tag j u:Rat) else 0)

theorem batch_nonneg (j : Fin 21) (L : List (Task F 21 3)) (i : Fin b) :
    0≤A.batch tag j L i := by
  have p := rowMass_le L (fun _ => 0) (fun u => if u.read.guest=i then (A.cost tag j u:Rat) else 0)
    (fun _ _ => by split; exact Rat.natCast_nonneg; exact Rat.le_refl)
  rwa [rowMass_const,Rat.zero_mul] at p

theorem batch_cap (s : BlockStock F ρ T R) (j : Fin 21)
    (L U : List (Task F 21 3)) (same : A.postTasks ip=L++U) (i : Fin b) :
    A.batch tag j U i≤2*exactMean F ∧ A.batch tag j L i≤2*exactMean F := by
  have top := A.true_guest_bill ip i (s.sizes i) (s.near i).2
  have comp := rowMass_le (A.postTasks ip) (fun u => if u.read.guest=i then (A.cost tag j u:Rat) else 0)
    (fun u => if u.read.guest=i then (tipCount (F u.read.guest) u.original:Rat) else 0)
    (fun u _ => by split; exact Rat.natCast_le_natCast.mpr (A.cost_le tag j u); exact Rat.le_refl)
  have total := Rat.le_trans comp top
  rw [same] at total
  have left := A.batch_nonneg tag j L i
  have right := A.batch_nonneg tag j U i
  have t0 := s.t0
  change A.batch tag j (L++U) i≤_ at total
  have add : A.batch tag j (L++U) i=A.batch tag j L i+A.batch tag j U i := by
    unfold batch rowMass; simp only [List.map_append,List.sum_append]
  rw [add] at total
  grind
theorem batch_sum (j : Fin 21) (L : List (Task F 21 3)) (f : Fin b→Rat) :
    rowMass (List.finRange b) (fun i => A.batch tag j L i*f i)=
      rowMass L (fun u => (A.cost tag j u:Rat)*f u.read.guest) := by
  let pay (i : Fin b) (u : Task F 21 3) := if u.read.guest=i then (A.cost tag j u:Rat)*f u.read.guest else 0
  have byGuest (i : Fin b) : A.batch tag j L i*f i=rowMass L (pay i) := by
    unfold batch
    rw [Rat.mul_comm,←rowMass_scale]
    apply rowMass_congr
    intro u _
    by_cases h : u.read.guest=i <;> simp [pay,h,Rat.mul_zero,Rat.mul_comm]
  rw [rowMass_congr _ _ _ (fun i _ => byGuest i),rowMass_swap]
  apply rowMass_congr
  intro u _
  unfold pay
  rw [rowMass_point _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

noncomputable def suffixBook (s : BlockStock F ρ T R) (j : Fin 21) : WeightBook b :=
  ⟨fun _ i => A.batch tag j (A.lastTasks ip tag s j) i/exactMean F,
    fun _ i => Rat.mul_nonneg (A.batch_nonneg tag j _ i) (Rat.le_of_lt (Rat.inv_pos.mpr s.t0)),
    fun _ i => by
      apply Rat.le_of_mul_le_mul_right _ s.t0
      rw [Rat.div_mul_cancel (Rat.ne_of_gt s.t0)]
      exact (A.batch_cap ip tag s j ((A.postTasks ip).take (A.stopAt ip tag s j))
        (A.lastTasks ip tag s j) (List.take_append_drop _ _).symm i).1⟩

theorem suffix_total (s : BlockStock F ρ T R) (j : Fin 21) :
    totalWeight (A.suffixBook ip tag s j) 1*exactMean F=(mass (A.lastTasks ip tag s j) (A.cost tag j):Rat) := by
  rw [Rat.mul_comm,totalWeight,←rowMass_scale]
  have eq := A.batch_sum tag j (A.lastTasks ip tag s j) (fun _ => 1)
  simp only [Rat.mul_one,rowMass_nat] at eq
  rw [←eq]
  apply rowMass_congr
  intro i _
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt s.t0)

theorem suffix_column (s : BlockStock F ρ T R) (j : Fin 21) (mask : Fin b→Fin b→Bool) (x : Fin b) :
    columnWeight (A.suffixBook ip tag s j) mask 1 x*exactMean F=
      rowMass (A.lastTasks ip tag s j) (fun u => if mask u.read.guest x then (A.cost tag j u:Rat) else 0) := by
  let g (i : Fin b) := bit mask i x
  rw [Rat.mul_comm,columnWeight,←rowMass_scale]
  have eq := A.batch_sum tag j (A.lastTasks ip tag s j) g
  refine Eq.trans ?_ (Eq.trans eq ?_)
  · apply rowMass_congr
    intro i _
    rw [←Rat.mul_assoc,Rat.mul_comm (exactMean F)]
    change _/exactMean F * exactMean F * _=_
    rw [Rat.div_mul_cancel (Rat.ne_of_gt s.t0)]
  · apply rowMass_congr
    intro u _
    by_cases h : mask u.read.guest x=true <;> simp [g,bit,h,Rat.mul_one,Rat.mul_zero]


/-- A single deterministic type on a complete native post trace.
A run in tiny mode may only project onto the nonordinary type;
a run in deterministic mode supports both projections. -/
structure Bench (C : Prepared F (exactMean F) ρ) (T R d : Nat) where
  stock : BlockStock F ρ T R
  plan : Plan C 21 T R
  ip : (i : Fin b)→Fin (F i).order→Fin 21
  joint : plan.JointPools ip
  mask : Fin b→Fin b→Bool
  books : Fin 21→WeightBook b
  check : ∀ j,(CyclicCells.pool b (by have h := stock.large; omega) books j).Checked
    sigma (slack (cellSize b j) d) mask
  X : Ledger F 3
  st : List (Fin b)
  sample : Trace (layout b (by have h := stock.large; omega) mask) (.owners C.owners)
    (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) plan.tasks st X
  initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (plan.carriedLedger ip X).usage
  tiny : Bool
  tag : Bool
  deterministic : (tiny && tag)=false
  tilt : TiltFamily b
  dummy : Fin b
  D : Walk.Certified (P:=postLayout b (by have h := stock.large; omega) mask)
    (m:=.owners C.owners) (a:=dummy) (stop:=plan.nativeStop ip tiny)
    (policy:=choosePolicy _ _ (plan.nativeKind tiny) tilt.weight tilt.positive (plan.nativePrice ip X))
    (plan.PolicyInvariant ip (postLayout b (by have h := stock.large; omega) mask) X tiny)
    (plan.carriedLedger ip X) (plan.postTasks ip)
  word : List (Fin b)
  reach : D.run.Reached word
  safe : plan.nativeStop ip tiny (D.walk.realized word)=false

noncomputable def Accepted.bench (W : Accepted C T R d z) : Bench C T R d :=
  ⟨W.stock,W.plan,W.ip,W.joint,W.mask,W.plan.pairBook W.ip W.stock.t0 W.stock.sizes
    (fun j => (W.stock.near j).2),W.check,W.X,W.st,W.sample,W.initialBad,true,false,rfl,
    W.tilt,W.dummy,W.D,W.word,W.reach,W.safe⟩

def Bench.Test (W : Bench C T R d) : Prop :=
  ∀ j x,sigma*totalWeight (W.plan.suffixBook W.ip W.tag W.stock j) 1-slack (cellSize b j) d ≤
    columnWeight (W.plan.suffixBook W.ip W.tag W.stock j) W.mask 1 x

def TerminalTest (W : Accepted C T R d z) : Prop := W.bench.Test
theorem accepted_suffix {n Q k N K : Nat} (s : BlockStock F ρ T R)
    (nums : TinyNumerics C T R d z n Q k N K) :
    ∃ W : Accepted C T R d z,TerminalTest W :=
  accepted_of_tiny_with s nums (fun P addr => P.suffixBook addr false s)

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
