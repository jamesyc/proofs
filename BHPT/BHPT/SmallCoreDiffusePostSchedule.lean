module
public import BHPT.SmallCoreDiffuseLiveDegree

@[expose] public section

/-! After sampling, process exactly the unplanted suffix of each
original rooted core. Bad and both good types stay interleaved; no
type is allowed to reorder a child ahead of its parent. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted.Hybrid.TinyTape
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

noncomputable def laterSites (i : Fin b) : List (Fin (F i).order) :=
  (order (F i) (A.root i) (C.initial.live i)).drop (A.sites i).length

theorem full_order (i : Fin b) :
    A.sites i++A.laterSites i=order (F i) (A.root i) (C.initial.live i) :=
  List.prefix_iff_eq_append.mp (A.genuine i)

theorem later_site (i : Fin b) (u : Fin (F i).order) :
    u∈A.laterSites i ↔ u∈order (F i) (A.root i) (C.initial.live i) ∧ u∉A.sites i := by
  have nd := order_distinct (F i) (A.root i) (C.initial.live i)
  rw [←A.full_order i,List.nodup_append] at nd
  constructor
  · intro mem
    refine ⟨A.full_order i ▸ List.mem_append_right _ mem,?_⟩
    exact fun old => nd.2.2 u old u mem rfl
  · intro ⟨mem,ns⟩
    exact (List.mem_append.mp (A.full_order i |>.symm ▸ mem)).resolve_left ns

noncomputable def postTasks : List (Task F 21 3) :=
  (List.finRange b).flatMap (fun i => (A.laterSites i).map (A.postTask ip i))

theorem post_task_iff (s : Task F 21 3) :
    s∈A.postTasks ip ↔ ∃ i u,u∈A.laterSites i ∧ s=A.postTask ip i u := by
  unfold postTasks
  constructor
  · intro sm
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp sm
    obtain ⟨u,um,e⟩ := List.mem_map.mp h
    exact ⟨i,u,um,e.symm⟩
  · rintro ⟨i,u,um,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨u,um,rfl⟩⟩

theorem actual_post_prefix {L : List (Task F 21 3)} (sub : L⊆A.postTasks ip) : A.Native ip L := by
  intro s sm
  obtain ⟨i,u,um,eq⟩ := (A.post_task_iff ip s).mp (sub sm)
  exact ⟨i,u,((A.later_site i u).mp um).1,eq⟩

theorem post_ids : ((A.postTasks ip).map PrefixBills.id).Nodup := by
  unfold postTasks
  rw [List.map_flatMap]
  change List.Pairwise (fun a c => a≠c) _
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.map_map]
    have nd := (List.nodup_append.mp ((A.full_order i).symm ▸ order_distinct _ _ _)).2.1
    apply List.Pairwise.map _ _ nd
    intro u v ne eq
    change (⟨i,u⟩ : PrefixBills.OriginalId F)=⟨i,v⟩ at eq
    exact ne (eq_of_heq (Sigma.mk.inj eq).2)
  · apply (List.nodup_finRange b).imp
    intro i j ne x hx y hy eq
    rw [List.map_map] at hx hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst eq)

private def Earlier (s k : Task F 21 3) : Prop :=
  ∀ eq : s.read.guest=k.read.guest,
    (F k.read.guest).graph.depth (A.root k.read.guest) (eq ▸ s.original)≤
      (F k.read.guest).graph.depth (A.root k.read.guest) k.original

private theorem post_earlier : (A.postTasks ip).Pairwise A.Earlier := by
  unfold postTasks
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    have hs := order_parent_first (F i) (A.root i) (C.initial.live i)
    rw [←A.full_order i,List.pairwise_append] at hs
    apply List.Pairwise.map (A.postTask ip i) _ hs.2.1
    intro u v depth eq
    have h : eq=rfl := Subsingleton.elim _ _
    cases h
    exact depth
  · apply (List.nodup_finRange b).imp
    intro i j ne s sm t tm eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp sm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp tm
    exact False.elim (ne eq)

private theorem sample_earlier (i : Fin b) (u : Fin (F i).order)
    (um : u∈A.laterSites i) (s : Task F 21 3) (sm : s∈A.tasks)
    (eq : s.read.guest=i) :
    (F i).graph.depth (A.root i) (eq ▸ s.original)≤(F i).graph.depth (A.root i) u := by
  obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp sm
  change j=i at eq
  subst j
  have hs := order_parent_first (F i) (A.root i) (C.initial.live i)
  rw [←A.full_order i,List.pairwise_append] at hs
  exact hs.2.2 v vm u um

/-- Freshness and the true 2,001 predecessor cap hold jointly at every
literal cut in the actual interleaved chronological post schedule. -/
theorem geometry_at_post_cut
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {W V : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : Trace Qp (.owners C.owners) (A.carriedLedger ip X) W pt E)
    (i : Fin b) (u : Fin (F i).order) (atTask : A.postTasks ip=W++A.postTask ip i u::V) :
    u∉E.block.live i ∧ (E.block.predecessorNames i u).length≤2001 := by
  have cm : A.postTask ip i u∈A.postTasks ip := atTask ▸ List.mem_append_right W List.mem_cons_self
  have um : u∈A.laterSites i := by
    obtain ⟨j,v,vm,e⟩ := (A.post_task_iff ip _).mp cm
    have h : (⟨i,u⟩ : PrefixBills.OriginalId F)=⟨j,v⟩ := congrArg PrefixBills.id e
    obtain rfl := congrArg Sigma.fst h
    exact eq_of_heq (Sigma.mk.inj h).2 ▸ vm
  obtain ⟨unfixed,unsampled⟩ := (A.later_site i u).mp um
  have not_seed := (order_iff _ _ _ _).mp unfixed |>.2
  have oldPost (s : Task F 21 3) (sm : s∈W) (eq : s.read.guest=i) :
      (F i).graph.depth (A.root i) (eq ▸ s.original)≤(F i).graph.depth (A.root i) u := by
    have hs := A.post_earlier ip
    rw [atTask,List.pairwise_append] at hs
    exact hs.2.2 s sm _ List.mem_cons_self eq
  have Xfresh : u∉X.block.live i := by
    intro used
    obtain ⟨s,sm,eq,e⟩ := sample.new_original_has_task i u used not_seed
    obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp sm
    change j=i at eq
    subst j
    exact unsampled (e ▸ vm)
  constructor
  · intro used
    obtain ⟨s,sm,eq,e⟩ := run.new_original_has_task i u used Xfresh
    have same : PrefixBills.id s=PrefixBills.id (A.postTask ip i u) := by
      cases eq
      exact congrArg (Sigma.mk s.read.guest) e
    have nd := A.post_ids ip
    rw [atTask,List.map_append,List.map_cons,List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_map.mpr ⟨s,sm,rfl⟩) _ List.mem_cons_self same
  · let fixed := C.initial.live i
    let rest := (E.block.live i).filter (fun x => decide (x∉fixed))
    have keep := sample.keeps_original.trans run.keeps_original
    have sorted : (E.block.live i).Perm (fixed++rest) := by
      apply (List.perm_ext_iff_of_nodup (E.block.distinct i) ?_).mpr
      · intro x
        simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,rest]
        exact ⟨fun has => if h : x∈fixed then .inl h else .inr ⟨has,h⟩,
          fun h => h.elim (fun z => (keep i x z).1) And.left⟩
      · exact List.nodup_append.mpr ⟨C.initial.distinct i,(E.block.distinct i).filter _,
          fun a am x xm eq => of_decide_eq_true (List.mem_filter.mp xm).2 (eq ▸ am)⟩
    have pred := E.block.predecessor_cap_from_root_order i (A.root i) u fixed rest sorted (fun v vm => by
      obtain ⟨used,nonseed⟩ := List.mem_filter.mp vm
      by_cases prev : v∈X.block.live i
      · obtain ⟨s,sm,eq,value⟩ := sample.new_original_has_task i v prev (of_decide_eq_true nonseed)
        exact value ▸ A.sample_earlier i u um s sm eq
      · obtain ⟨s,sm,eq,value⟩ := run.new_original_has_task i v used prev
        exact value ▸ oldPost s sm eq)
    exact Nat.le_trans pred (Nat.add_le_add_right (C.seed_count i) 1)


theorem post_schedule_covers_core
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : Trace Qp (.owners C.owners) (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (i : Fin b) :
    (E.block.live i).Perm (F i).coreLabels := by
  have suff := A.actual_post_prefix ip (List.Subset.refl (A.postTasks ip))
  have core := run.live_core
    (sample.live_core (fun i u um => (C.initial_core i u um).1) (fun s sm => by
      obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
      exact (A.prefix_core i u um).1))
    (fun s sm => by
      obtain ⟨i,u,um,rfl⟩ := suff s sm
      exact ((order_iff _ _ _ _).mp um).1)
  apply (List.perm_ext_iff_of_nodup (E.block.distinct i) ((List.nodup_finRange _).filter _)).mpr
  intro u
  refine ⟨core i u,fun um => ?_⟩
  by_cases seed : u∈C.initial.live i
  · exact (sample.keeps_original.trans run.keeps_original i u seed).1
  · have ord : u∈order (F i) (A.root i) (C.initial.live i) := (order_iff _ _ _ _).mpr ⟨um,seed⟩
    rw [←A.full_order i,List.mem_append] at ord
    rcases ord with inside | later
    · have tm : A.task i u∈A.tasks := (A.task_iff _).mpr ⟨i,u,inside,rfl⟩
      exact (run.keeps_original i u (run_task_live sample _ tm)).1
    · exact run_task_live run _ ((A.post_task_iff ip _).mpr ⟨i,u,later,rfl⟩)

open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells

private theorem good_palette_at_cut
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (books : Fin 21→WeightBook b)
    (E : Ledger F 3) (live : E.block.LiveCore) (core : ∀ i,(F i).coreCount≤T)
    (degree : ∀ x,E.block.used.degree x≤K R*T) (big : 1000000≤R)
    (i : Fin b) (u : Fin (F i).order) (pred : (E.block.predecessorNames i u).length≤2001)
    (goodRow : A.goodFlagNative (A.postTask ip i u)=true)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let step := A.postTask ip i u
    let P := postLayout b large mask
    let q := cellSize b (ip i u)
    let O := options P (.owners C.owners) E step
    (step.base P).length≤O.length+q/(1000*R^40) ∧
      (99:Rat)/100*sigma*(q:Rat)≤(O.length:Rat) := by
  let step := A.postTask ip i u
  let P := postLayout b large mask
  let q := cellSize b (ip i u)
  let O := options P (.owners C.owners) E step
  have active : step.active=[] := by
    change good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u=true at goodRow
    simp [step,postTask,goodRow]
  have opts : O=E.block.offered i u (.owners C.owners) (step.base P) [] := by
    unfold O options
    rw [active]
    rfl
  have occ (j : Fin b) : (E.block.occupied j).length≤T :=
    Nat.le_trans (E.block.occupied_core_count live j) (core j)
  have prot := E.block.owners_ban_length i C.owners T 2000 8 occ
    (C.labels.owned_capacity C.design i) (fun x => Nat.le_of_eq (C.labels.roster_count C.design x))
  have count := E.block.side_budget i u (.owners C.owners) (step.base P) [] (step.base_nodup _)
    T 0 (T*8*2000) 2001 (K R*T) (occ i) prot pred
    (fun x _ => Nat.le_trans (E.block.used_neighbors_degree_bound x) (degree x)) (by simp)
  rw [←opts] at count
  have fee : T+T*8*2000+K R*T*2001≤PaperPressure.side R T := by
    unfold PaperPressure.side
    have e : T*8*2000=16000*T := by rw [Nat.mul_assoc,Nat.mul_comm T]
    rw [e,Nat.mul_comm (K R*T) 2001]
    have cmp := Nat.mul_le_mul_right (K R*T) (show 2001≤2001+2*R^2 by omega)
    omega
  have cap := Nat.le_trans fee (side_scale R T q big micro)
  have paid : (step.base P).length≤O.length+q/(1000*R^40) := by omega
  have floor := base_mask_floor large mask books step err check small
  have extra := core_loss_coarse R q big
  have real := Rat.natCast_le_natCast.mpr paid
  push_cast at real
  change (199:Rat)/200*sigma*(q:Rat)≤_ at floor
  have nz := Rat.mul_nonneg sigma_unit.1 (Rat.natCast_nonneg (a:=q))
  exact ⟨paid,by grind⟩

/-- Whole sequential loop on the original schedule: the settled
prefix itself justifies the next physical menu. Good positions get
the stronger .99σq palette; the bad selector keeps its .95σq floor. -/
theorem scheduled_guarded_next
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (books : Fin 21→WeightBook b)
    {Qs : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {W V : List (Task F 21 3)} {take : Task F 21 3→Bool} {tiny : Bool}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : A.GuardedGoodPrefix (postLayout b large mask) (.owners C.owners)
      (A.carriedLedger ip X) take tiny W pt E)
    (i : Fin b) (u : Fin (F i).order) (atTask : A.postTasks ip=W++A.postTask ip i u::V)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let P := postLayout b large mask
    let step := A.postTask ip i u
    let q := cellSize b (ip i u)
    let O := options P (.owners C.owners) E step
    ready P (.owners C.owners) E step ∧ (95:Rat)/100*sigma*(q:Rat)≤(O.length:Rat) ∧
      (A.goodFlagNative step=true→
        (step.base P).length≤O.length+q/(1000*R^40) ∧ (99:Rat)/100*sigma*(q:Rat)≤(O.length:Rat)) := by
  have actual := A.actual_post_prefix ip (fun s (sm : s∈W) => atTask ▸ List.mem_append_left _ sm)
  obtain ⟨trace,_⟩ := A.guarded_good_prefix_caps ip run actual sizes upper tip t0 (by omega)
    (Rat.le_trans ρtiny (by decide +kernel))
  obtain ⟨fresh,pred⟩ := A.geometry_at_post_cut ip sample trace i u atTask
  have poor := A.guarded_next_ready ip large mask books sample run actual t0 T0 big ρtiny (by omega)
    sizes upper core tip initialBad i u fresh (Nat.le_trans pred (by omega))
    micro (cell_balanced b large _) err check small
  have used := A.guarded_good_prefix_degree ip sample run actual t0 T0 big ρtiny (by omega)
    sizes upper core tip initialBad
  have live := trace.live_core (sample.live_core (fun i u um => (C.initial_core i u um).1)
    (fun s sm => by
      obtain ⟨j,v,vm,rfl⟩ := (A.task_iff s).mp sm
      exact (A.prefix_core j v vm).1))
    (fun s sm => by
      obtain ⟨j,v,vm,rfl⟩ := actual s sm
      exact ((order_iff _ _ _ _).mp vm).1)
  exact ⟨poor.1,poor.2,fun goodElse =>
    A.good_palette_at_cut ip large mask books E live core used big i u pred goodElse micro err check small⟩


open Weighted Weighted.Hybrid

/-- At any accepted scheduled prefix, a later ordinary position
has the true measured-tilt weighted row, including both denominator
tiers and the mean on the actual named host. -/
theorem scheduled_ordinary_row
    (large : 462≤b) (mask : Fin b→Fin b→Bool) (books : Fin 21→WeightBook b)
    {X E : Ledger F 3} {st pt : List (Fin b)} {W V : List (Task F 21 3)}
    {take : Task F 21 3→Bool} {tiny : Bool}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (run : A.GuardedGoodPrefix (postLayout b large mask) (.owners C.owners)
      (A.carriedLedger ip X) take tiny W pt E)
    (i : Fin b) (u : Fin (F i).order) (atTask : A.postTasks ip=W++A.postTask ip i u::V)
    (ordinary : u∈A.ordinarySites i)
    (stock : ∀ j,(92:Rat)/100*exactMean F≤A.ordinaryMean ip j)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (micro : 1000*R^100*T≤cellSize b (ip i u))
    (err : Rat) (check : (CyclicCells.pool b large books (ip i u)).Checked sigma err mask)
    (small : err≤(1:Rat)/200*sigma*(cellSize b (ip i u):Rat)) :
    let P := postLayout b large mask
    let step := A.postTask ip i u
    let q := cellSize b (ip i u)
    let O := options P (.owners C.owners) E step
    let V := A.measuredOrdinaryTilt sample rfl large t0 T0 ρtiny core tip (A.ordinaryMean ip) stock
    ∃ row : Hybrid.Row P (.owners C.owners) E step, row.labels=O ∧
      (95:Rat)/100*sigma*(q:Rat)≤rowMass O V.weight ∧
      (V.goodFlag large books mask (outlierScale R) (ip i u) i=true →
        (sigma-2*outlierScale R)*(q:Rat)≤rowMass O V.weight ∧
        rowMass O V.weight≤(sigma+2*outlierScale R)*(q:Rat)) ∧
      ∀ x,row.law.average (fun y => if y.val=x then (tipCount (F i) u:Rat) else 0)=
        if x∈O then (tipCount (F i) u:Rat)*V.weight x/rowMass O V.weight else 0 := by
  let P := postLayout b large mask
  let step := A.postTask ip i u
  let V := A.measuredOrdinaryTilt sample rfl large t0 T0 ρtiny core tip (A.ordinaryMean ip) stock
  have paid := A.scheduled_guarded_next ip large mask books sample run i u atTask t0 T0 big ρtiny
    sizes upper core tip initialBad micro err check small
  have goodRow : A.goodFlagNative step=true :=
    (Bool.and_eq_true_iff.mp (List.mem_filter.mp ordinary).2).2
  have ok := paid.2.2 goodRow
  have two := native_plate_bounds V large mask books (.owners C.owners) E step (outlierScale R) _
    ok.1 (core_loss_tiny R (cellSize b (ip i u)) big) ok.2
  let r := Hybrid.Row.weighted paid.1 V.weight V.positive
  exact ⟨r,rfl,two.1,two.2,fun x => Hybrid.Row.weighted_named paid.1 V.weight V.positive x _⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
