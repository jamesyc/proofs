module
public import BHPT.SmallCoreDiffuseJointPools

@[expose] public section

/-! Count the three large bills in each actual cell. This is an
identity on any admissible pair of traces: implementation of the
choice policy is irrelevant, but final placement is not. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory
open Weighted.Hybrid.TinyTape MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b}
  {X E : Ledger F 3} {st pt : List (Fin b)}

theorem sample_bill
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (shape : Qs.poolOf=label) (j : Fin 21) :
    rowMass (List.finRange (cellSize b j)) (fun u => (X.usage 1 (location b j u):Rat))=
      rowMass (List.finRange b) (fun i => rowMass (A.goodList i)
        (fun u => if A.pool i u=j then w F i u else 0)) := by
  rw [rowMass_nat]
  change (poolUsage X 1 j:Rat)=_
  have seed : poolUsage (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) 1 j=0 := by
    change mass _ (fun _ => 0)=0
    rw [mass_const,Nat.zero_mul]
  rw [sample_pool_charge shape sample,seed,Nat.zero_add,←rowMass_nat]
  unfold tasks
  rw [SampleFactorial.rowMass_flatMap]
  apply rowMass_congr
  intro i _
  unfold goodList
  rw [rowMass_map,rowMass_filter]
  apply rowMass_congr
  intro u _
  let g := good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
  change ((if A.pool i u=j then (if g then tipCount (F i) u else 0) else 0 : Nat):Rat)=
    if g then (if A.pool i u=j then w F i u else 0) else 0
  cases g <;> by_cases e : A.pool i u=j <;> simp [e,w]

theorem booked_pool_identity
    {S : Ledger F 3} {W : List (Chronology.Task F 21 3)}
    (post : Trace Qp m S W pt E) (shape : Qp.poolOf=label)
    (take : Chronology.Task F 21 3→Bool) (j : Fin 21) :
    rowMass (List.finRange (cellSize b j)) (fun u => (A.goodBook E W take (location b j u):Rat))=
      rowMass W (fun s =>
        if take s && A.goodFlagNative s && decide (s.read.pool=j)
        then w F s.read.guest s.original else 0) := by
  let load (s : Chronology.Task F 21 3) :=
    if take s && A.goodFlagNative s then tipCount (F s.read.guest) s.original else 0
  let loc (s : Chronology.Task F 21 3) := (E.block.placement s.read.guest).image s.original
  let fee (u : Fin (cellSize b j)) (s : Chronology.Task F 21 3) :=
    ((if location b j u=loc s then load s else 0 : Nat):Rat)
  have read (u : Fin (cellSize b j)) : (A.goodBook E W take (location b j u):Rat)=rowMass W (fee u) := by
    unfold goodBook
    rw [←rowMass_nat]
    apply rowMass_congr
    intro s _
    by_cases eq : location b j u=loc s
    · rw [eq]; simp only [fee,load,eq,loc,decide_true,Bool.and_true,↓reduceIte]
    · have no : loc s≠location b j u := Ne.symm eq
      unfold loc at eq no
      simp [fee,loc,eq,no]
  rw [rowMass_congr _ _ _ (fun u _ => read u),MaskGram.rowMass_swap _ _ fee]
  apply rowMass_congr
  intro s sm
  have locEq : label (loc s)=s.read.pool := shape ▸ final_pool post s sm
  unfold fee
  rw [rowMass_nat,point_payment,locEq]
  by_cases eq : s.read.pool=j <;> simp [eq,load,w]
  split <;> simp_all

theorem post_bill (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (shape : Qp.poolOf=label) (j : Fin 21) :
    rowMass (List.finRange (cellSize b j))
      (fun u => (A.goodBook E (A.postTasks ip) (fun _ => true) (location b j u):Rat))=
      rowMass (List.finRange b) (fun i => rowMass (A.postGood i)
        (fun u => if ip i u=j then w F i u else 0)) := by
  rw [A.booked_pool_identity post shape]
  unfold postTasks
  rw [SampleFactorial.rowMass_flatMap]
  apply rowMass_congr
  intro i _
  unfold postGood
  rw [rowMass_map,rowMass_filter]
  apply rowMass_congr
  intro u _
  let g := good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
  change (if true && g && decide (ip i u=j) then w F i u else 0)=
    if g then (if ip i u=j then w F i u else 0) else 0
  cases g <;> by_cases e : ip i u=j <;> simp [e]

theorem physical_cell_bill
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (shape : Qs.poolOf=label) (shape' : Qp.poolOf=label) (j : Fin 21) :
    rowMass (List.finRange (cellSize b j)) (fun u => A.largeBills ip X E (location b j u))=
      rowMass (List.finRange b) (fun i => A.cellBill ip i j) := by
  have eq (x : Fin b) : A.largeBills ip X E x=
      (X.usage 1 x:Rat)+(A.goodBook E (A.postTasks ip) (fun _ => true) x:Rat) := by
    rw [A.split_all ip E x,Rat.natCast_add]
    exact Rat.add_assoc _ _ _
  unfold cellBill
  rw [rowMass_congr _ _ _ (fun u _ => eq (location b j u)),rowMass_add,
    A.sample_bill sample shape,A.post_bill ip post shape',rowMass_add]

theorem physical_cell_cap
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (shape : Qs.poolOf=label) (shape' : Qp.poolOf=label)
    (joint : A.JointPools ip) (balanced : ∀ i j,PoolBound (ρ:=ρ) A.pool i j (A.goodList i))
    (sizes : ∀ i,2≤(F i).size) (b0 : 0<b) (j : Fin 21) :
    21*rowMass (List.finRange (cellSize b j)) (fun u => A.largeBills ip X E (location b j u))≤
      (b:Rat)*exactMean F+126*ρ*exactMean F*(b:Rat) := by
  have h := rowMass_le (List.finRange b) (fun i => 21*A.cellBill ip i j)
    (fun i => ((F i).size:Rat)+126*ρ*exactMean F)
    (fun i _ => A.guest_cell_bill ip joint balanced sizes i j)
  rw [rowMass_scale,rowMass_add,rowMass_const,List.length_finRange,exact_mean_weights,
    ←exact_mean_total F b0] at h
  rw [A.physical_cell_bill ip sample post shape shape']
  exact h

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
