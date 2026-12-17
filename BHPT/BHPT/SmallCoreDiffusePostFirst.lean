module
public import BHPT.SmallCoreDiffuseOrdinaryStock

@[expose] public section

/-! The measured tilt has an actual first post-sample weighted draw
on the same tested host mask, not just a reference distribution. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells
open Weighted Weighted.Hybrid TinyTape PaperPressure LoadCaps
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}

noncomputable def firstOrdinaryTask (_A : Plan C 21 T R)
    (ip : (i : Fin b)→Fin (F i).order→Fin 21) (i : Fin b) (u : Fin (F i).order) :
    Task F 21 1 :=
  let t := exactMean F
  let r : Rat := min 1 (max 0 ((tipCount (F i) u:Rat)/t))
  ⟨⟨i,ip i u,r,by unfold r; rw [Rat.min_def,Rat.max_def]; split <;> split <;> grind,
    by unfold r; rw [Rat.min_def]; split <;> grind⟩,u,fun _ => tipCount (F i) u,[],fun _ => 0⟩

private theorem after_sample_geometry (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (run : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (i : Fin b) (u : Fin (F i).order) (hm : u∈A.ordinarySites i) :
    u∉E.block.live i ∧ (E.block.predecessorNames i u).length≤2001 := by
  have r := List.mem_filter.mp hm
  have cell : i∉C.labels.all ∧ u∉A.sites i ∧ tipCount (F i) u≤C.threshold :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp r.2).1
  have off := (order_iff _ _ _ _).mp r.1
  constructor
  · intro used
    obtain ⟨s,sm,eq,same⟩ := run.new_original_has_task _ _ used off.2
    obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp sm
    change j=i at eq
    subst j
    have hit : v=u := same
    exact cell.2.1 (hit ▸ vm)
  · have depth (s : Task F 21 3) (sm : s∈A.tasks) (eq : s.read.guest=i) :
        (F i).graph.depth (A.root i) (eq ▸ s.original)≤(F i).graph.depth (A.root i) u := by
      obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp sm
      change j=i at eq
      subst j
      obtain ⟨tail,rest⟩ := A.genuine i
      have sort := order_parent_first (F i) (A.root i) (C.initial.live i)
      rw [←rest,List.pairwise_append] at sort
      have here : u∈A.sites i++tail := rest ▸ r.1
      exact sort.2.2 _ vm _ ((List.mem_append.mp here).resolve_left cell.2.1)
    have pre := run.predecessor_cap_from_trace i (A.root i) u depth
    change (E.block.predecessorNames i u).length≤(C.initial.live i).length+1 at pre
    exact Nat.le_trans pre (Nat.add_le_add_right (C.seed_count i) 1)

private theorem after_sample_degree (A : Plan C 21 T R) {Q : SampleFactorial.PoolLayout b 21}
    {E : Ledger F 3} {xs : List (Fin b)}
    (run : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (t0 : 0<exactMean F) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    E.block.LiveCore ∧ ∀ x,E.block.used.degree x≤K R*T := by
  have orig (s : Task F 21 3) (hm : s∈A.tasks) :
      ∃ (read : SampleFactorial.Site b 21) (root u : Fin (F read.guest).order),
        u∈(F read.guest).coreLabels ∧ s=sampleTask (exactMean F) T R read root u (C.initial.live read.guest) := by
    obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp hm
    exact ⟨A.read j v,A.root j,v,(A.prefix_core _ _ vm).1,rfl⟩
  exact ⟨run.live_core (fun i u um => (C.initial_core i u um).1)
    (fun s sm => (A.task_bad_charge s sm).1),
    SampleBank.paper_degree_for_native_tasks C run t0 big T0 ρtiny coreCap tip orig⟩

theorem first_ordinary_menu (A : Plan C 21 T R) {E : Ledger F 3} {xs : List (Fin b)}
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (run : Trace (layout b large mask) (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (ip : (i : Fin b)→Fin (F i).order→Fin 21) (i : Fin b) (u : Fin (F i).order)
    (native : u∈A.ordinarySites i)
    (t0 : 0<exactMean F) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (e : Rat) (checked : (CyclicCells.pool b large W (ip i u)).Checked sigma e mask)
    (err : e≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let Q := postLayout b large mask
    let S : Ledger F 1 := ⟨E.block,fun _ _ => 0⟩
    let step := A.firstOrdinaryTask ip i u
    ready Q (.owners C.owners) S step ∧
      (step.base Q).length≤(options Q (.owners C.owners) S step).length+
        cellSize b (ip i u)/(1000*R^40) ∧
      (99:Rat)/100*sigma*(cellSize b (ip i u):Rat)≤
        ((options Q (.owners C.owners) S step).length:Rat) := by
  let Q := postLayout b large mask
  let S : Ledger F 1 := ⟨E.block,fun _ _ => 0⟩
  let step := A.firstOrdinaryTask ip i u
  have h := A.after_sample_geometry run i u native
  have d := A.after_sample_degree run t0 big T0 ρtiny coreCap tip
  have occ (i) := Nat.le_trans (E.block.occupied_core_count d.1 i) (coreCap i)
  have protection := E.block.owners_ban_length i C.owners T 2000 8 occ
    (C.labels.owned_capacity C.design i) (fun x => Nat.le_of_eq (C.labels.roster_count C.design x))
  let q := cellSize b (ip i u)
  have dec := E.block.side_budget i u (.owners C.owners) (step.base Q) [] (step.base_nodup Q)
    T 0 (T*8*2000) 2001 (K R*T) (occ i) protection h.2
    (fun x _ => Nat.le_trans (E.block.used_neighbors_degree_bound x) (d.2 x)) (by simp)
  have lower := base_mask_floor large mask W step e checked err
  have margin : T+T*8*2000+K R*T*2001≤PaperPressure.side R T := by
    unfold PaperPressure.side
    have eq : T*8*2000=16000*T := by rw [Nat.mul_assoc,Nat.mul_comm T]
    rw [eq]
    have z := Nat.mul_le_mul_right (K R*T) (show 2001≤2001+2*R^2 by omega)
    rw [Nat.mul_comm (K R*T) 2001]
    omega
  have cost := Nat.le_trans margin (side_scale R T q big micro)
  have l : (step.base Q).length≤(options Q (.owners C.owners) S step).length+q/(1000*R^40) := by
    change (step.base Q).length≤(options Q (.owners C.owners) S step).length+T+T*8*2000+K R*T*2001+0 at dec
    omega
  have fee := core_loss_coarse R q big
  have cast := Rat.natCast_le_natCast.mpr l
  push_cast at cast
  change (199:Rat)/200*sigma*(q:Rat)≤_ at lower
  have live : (99:Rat)/100*sigma*(q:Rat)≤((options Q (.owners C.owners) S step).length:Rat) := by
    have n := Rat.mul_nonneg sigma_unit.1 (Rat.natCast_nonneg (a:=q))
    grind
  refine ⟨⟨h.1,?_⟩,l,live⟩
  apply post_fits
  have n := Rat.mul_nonneg sigma_unit.1 (Rat.natCast_nonneg (a:=q))
  change (95:Rat)/100*sigma*(q:Rat)≤_
  grind

/-- One complete paid proportional row, with exact mean for each
physical target and both paper denominator bounds. -/
theorem first_ordinary_weighted_row (A : Plan C 21 T R) {E : Ledger F 3} {xs : List (Fin b)}
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (W : Fin 21→WeightBook b)
    (run : Trace (layout b large mask) (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks xs E)
    (ip : (i : Fin b)→Fin (F i).order→Fin 21) (i : Fin b) (u : Fin (F i).order)
    (native : u∈A.ordinarySites i) (stock : ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean ip j)
    (t0 : 0<exactMean F) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (e : Rat) (checked : (CyclicCells.pool b large W (ip i u)).Checked sigma e mask)
    (err : e≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let Q := postLayout b large mask
    let S : Ledger F 1 := ⟨E.block,fun _ _ => 0⟩
    let step := A.firstOrdinaryTask ip i u
    let V := A.measuredOrdinaryTilt run rfl large t0 T0 ρtiny coreCap tip (A.ordinaryMean ip) stock
    let O := options Q (.owners C.owners) S step
    ∃ row : Hybrid.Row Q (.owners C.owners) S step, row.labels=O ∧
      (95:Rat)/100*sigma*(cellSize b (ip i u):Rat)≤rowMass O V.weight ∧
      (V.goodFlag large W mask (outlierScale R) (ip i u) i=true →
        (sigma-2*outlierScale R)*(cellSize b (ip i u):Rat)≤rowMass O V.weight ∧
        rowMass O V.weight≤(sigma+2*outlierScale R)*(cellSize b (ip i u):Rat)) ∧
      ∀ x, row.law.average (fun y => if y.val=x then (tipCount (F i) u:Rat) else 0)=
        if x∈O then (tipCount (F i) u:Rat)*V.weight x/rowMass O V.weight else 0 := by
  let Q := postLayout b large mask
  let S : Ledger F 1 := ⟨E.block,fun _ _ => 0⟩
  let step := A.firstOrdinaryTask ip i u
  let V := A.measuredOrdinaryTilt run rfl large t0 T0 ρtiny coreCap tip (A.ordinaryMean ip) stock
  have pay := A.first_ordinary_menu large mask W run ip i u native t0 big T0 ρtiny coreCap tip micro e checked err
  have fee := core_loss_tiny R (cellSize b (ip i u)) big
  have two := native_plate_bounds V large mask W (.owners C.owners) S step (outlierScale R) _
    pay.2.1 fee pay.2.2
  let row := Hybrid.Row.weighted pay.1 V.weight V.positive
  exact ⟨row,rfl,two.1,two.2,fun x => Hybrid.Row.weighted_named pay.1 V.weight V.positive x _⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
