module
public import BHPT.SmallCoreFinalStock

@[expose] public section

/-! Read the true host degrees from the native two-stage ledger. The
charged bad sites include carried sample rows exactly once. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
open SiteInventory LoadCaps PaperPressure
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b}
  {X E : Ledger F 3} {st pt : List (Fin b)}

private theorem sample_at_host
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (x : Fin b) :
    mass (A.tasks.map PrefixBills.id) (atHost X.block x)=
      X.usage 1 x+(A.carriedLedger ip X).usage 2 x := by
  rw [native_trace_actual_charge sample 1 x,A.carried_charge ip]
  change _=0+_+_
  rw [Nat.zero_add]
  unfold sampleBills mass
  rw [List.map_map,List.map_map]
  change mass A.tasks _=mass A.tasks _+mass A.tasks _
  rw [←mass_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,_,rfl⟩ := (A.task_iff _).mp sm
  let g := good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
  let y := (X.block.placement i).image u
  let w := tipCount (F i) u
  change (if y=x then w else 0)=
    (if y=x then (if g then w else 0) else 0)+(if y=x then (if g then 0 else w) else 0)
  cases g <;> by_cases e : y=x <;> simp [e]

private theorem post_at_host (x : Fin b) :
    mass ((A.postTasks ip).map PrefixBills.id) (atHost E.block x)=
      mass (A.postTasks ip) (fun s =>
        if (E.block.placement s.read.guest).image s.original=x then s.increment 2 else 0)+
      A.goodBook E (A.postTasks ip) (fun _ => true) x := by
  unfold goodBook
  rw [←mass_add]
  unfold mass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,_,rfl⟩ := (A.post_task_iff ip _).mp sm
  let g := good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u
  let y := (E.block.placement i).image u
  let w := tipCount (F i) u
  change (if y=x then w else 0)=
    (if y=x then (if g then 0 else w) else 0)+(if true && g && decide (y=x) then w else 0)
  cases g <;> by_cases e : y=x <;> simp [e]

theorem host_stock_identity (h : FullCore E.block)
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E) (x : Fin b) :
    (MultiLeaf.copies h.frames).rightDegree x=
      mass (current C.initial) (atHost C.initial x)+X.usage 1 x+E.usage 2 x+
      A.goodBook E (A.postTasks ip) (fun _ => true) x := by
  have samp := (current_roster C.initial).extend sample
  have after := Roster.extend (S:=A.carriedLedger ip X) samp post
  rw [host_stock h x after]
  have append (L M : List (Site F)) (S : State F) :
      mass (L++M) (atHost S x)=mass L (atHost S x)+mass M (atHost S x) := by
    simp only [mass,List.map_append,List.sum_append]
  rw [append,host_mass_preserved x samp post.keeps_original,append,
    host_mass_preserved x (current_roster C.initial) sample.keeps_original,
    A.sample_at_host ip sample x,A.post_at_host ip x,native_trace_actual_charge post 2 x]
  simp only [Nat.add_assoc]

private theorem floor_charge {s : Rat} (s0 : 0≤s) : (floorCap s:Rat)≤s := by
  have f0 : 0≤s.floor := Rat.le_floor_iff.mpr (by simpa using s0)
  unfold floorCap
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f0]
  exact Rat.floor_le s

/-- Combined price of all owner-pinned tips and all bad tips, including
both sides of the sample boundary. -/
def adverse (ρ t : Rat) (R : Nat) : Rat := 18*ρ*t+10000000*t/(R:Rat)^4

theorem owner_bad_charge (h : FullCore E.block)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (t0 : 0≤exactMean F) (ρ0 : 0≤ρ)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (x : Fin b) :
    (mass (current C.initial) (atHost C.initial x):Rat)+(E.usage 2 x:Rat)≤adverse ρ (exactMean F) R := by
  have cap := (A.post_local_caps ip post (A.actual_post_prefix ip (List.Subset.refl _))
    h.size upper core tip initialBad x).2.2
  have bound := Rat.natCast_le_natCast.mpr cap
  rw [Rat.natCast_add] at bound
  have inv0 : 0≤((R:Rat)^4)⁻¹ := by
    by_cases zero : (R:Rat)^4=0
    · rw [zero]; decide +kernel
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.lt_of_le_of_ne (Rat.pow_nonneg Rat.natCast_nonneg) (Ne.symm zero)))
  have one := floor_charge (show 0≤10000000*exactMean F/(R:Rat)^4 by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) t0) inv0)
  have two := floor_charge (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) ρ0) t0)
  have seed := C.owner_stock x t0 ρ0 tip
  unfold adverse
  grind

noncomputable def otherFlag (s : Chronology.Task F 21 3) : Bool := !(A.ordinaryFlag s)

theorem split_all (E : Ledger F 3) (x : Fin b) :
    A.goodBook E (A.postTasks ip) (fun _ => true) x=
      A.goodBook E (A.postTasks ip) A.ordinaryFlag x+
      A.goodBook E (A.postTasks ip) A.otherFlag x := by
  unfold goodBook
  rw [←mass_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  cases e : A.ordinaryFlag s <;> simp [otherFlag,e]

/-- The three high-accuracy placement bills. The two low-accuracy
bills (preassigned and bad) are paid from the guard bound above. -/
noncomputable def largeBills (X E : Ledger F 3) (x : Fin b) : Rat :=
  (X.usage 1 x:Rat)+(A.goodBook E (A.postTasks ip) A.ordinaryFlag x:Rat)+
    (A.goodBook E (A.postTasks ip) A.otherFlag x:Rat)

theorem host_degree_bill (h : FullCore E.block)
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E) (x : Fin b) :
    ((MultiLeaf.copies h.frames).rightDegree x:Rat)=
      A.largeBills ip X E x+(mass (current C.initial) (atHost C.initial x):Rat)+(E.usage 2 x:Rat) := by
  rw [A.host_stock_identity ip h sample post x,A.split_all ip E x]
  unfold largeBills
  push_cast
  grind

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
