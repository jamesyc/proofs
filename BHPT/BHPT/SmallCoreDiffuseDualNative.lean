module
public import BHPT.SmallCoreDiffusePairNoStop

@[expose] public section

/-! Fixed-host charges are assigned to the true earlier original
predecessor, and then to the final host at which that predecessor
was kept. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape MaskCoins.GlobalPools.CyclicCells
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)

private def older (s k : Task F 21 3) : Prop :=
  ∀ eq : s.read.guest=k.read.guest,
    (F k.read.guest).graph.depth (A.root k.read.guest) (eq ▸ s.original)≤
      (F k.read.guest).graph.depth (A.root k.read.guest) k.original

private theorem schedule_older : (A.postTasks ip).Pairwise A.older := by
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

theorem predecessor_is_real_child
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {W V : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp (.owners C.owners) (A.carriedLedger ip X) W pt E)
    (i : Fin b) (u : Fin (F i).order) (cut : A.postTasks ip=W++A.postTask ip i u::V)
    (v : Fin (F i).order) (vv : v∈E.block.live i)
    (adv : (F i).graph.Adj u v) :
    v∈C.initial.live i ∨ u∈children (F i) (A.root i) (C.initial.live i) v := by
  by_cases seeded : v∈C.initial.live i
  · exact .inl seeded
  · right
    have cm : A.postTask ip i u∈A.postTasks ip := cut ▸ List.mem_append_right W List.mem_cons_self
    have um : u∈A.laterSites i := by
      obtain ⟨j,w,wm,e⟩ := (A.post_task_iff ip _).mp cm
      have h : (⟨i,u⟩ : PrefixBills.OriginalId F)=⟨j,w⟩ := congrArg PrefixBills.id e
      obtain rfl := congrArg Sigma.fst h
      exact eq_of_heq (Sigma.mk.inj h).2 ▸ wm
    have noFix := (order_iff _ _ _ _).mp ((A.later_site i u).mp um).1
    have dd : (F i).graph.depth (A.root i) v≤(F i).graph.depth (A.root i) u := by
      by_cases sampled : v∈X.block.live i
      · obtain ⟨s,sm,eq,z⟩ := sample.new_original_has_task i v sampled seeded
        obtain ⟨j,w,wm,rfl⟩ := (A.task_iff s).mp sm
        change j=i at eq
        subst j
        have hs := order_parent_first (F i) (A.root i) (C.initial.live i)
        rw [←A.full_order i,List.pairwise_append] at hs
        exact z ▸ hs.2.2 w wm u um
      · obtain ⟨s,sm,eq,z⟩ := post.new_original_has_task i v vv sampled
        have hs := A.schedule_older ip
        rw [cut,List.pairwise_append] at hs
        exact z ▸ hs.2.2 s sm _ List.mem_cons_self eq
    have aa := (F i).graph.adj_symm adv
    exact (children_iff _ _ _ _ _).mpr ⟨noFix,aa,
      (adjacent_depth_direction (F i) (A.root i) aa).resolve_right (by omega)⟩

/-- The exact weighted reserve of future children at a placed
nonseed site, in the original tip units of the paper. -/
noncomputable def childCharge (i : Fin b) (u : Fin (F i).order) : Nat :=
  mass (children (F i) (A.root i) (C.initial.live i) u) (tipCount (F i))

theorem child_charge_cast (i : Fin b) (u : Fin (F i).order) :
    (A.childCharge i u:Rat)=futureWeight (F i) (A.root i) (C.initial.live i) u := by
  unfold childCharge futureWeight
  rw [rowMass_nat]

private theorem child_charge_guest_cap (i : Fin b) (u : Fin (F i).order)
    (size : 2≤(F i).size) (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    (A.childCharge i u:Rat)≤(101:Rat)/100*exactMean F := by
  rw [A.child_charge_cast]
  have all := future_weight_total (F i) (A.root i) (C.initial.live i) [u] (by simp)
  change futureWeight (F i) (A.root i) (C.initial.live i) u+0≤_ at all
  rw [Rat.add_zero] at all
  have t := tip_partition (F i) size
  have ct : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
  exact Rat.le_trans all (Rat.le_trans (Rat.natCast_le_natCast.mpr ct) upper)


noncomputable def childBook (X : Ledger F 3) (L : List (Task F 21 3)) (x : Fin b) : Nat :=
  mass L (fun s => if (X.block.placement s.read.guest).image s.original=x then
    A.childCharge s.read.guest s.original else 0)

private theorem book_charge_address (X : State F) (L : List (Task F 21 3)) (r : Fin 3) (x : Fin b) :
    bookAt X L r x=mass L (fun s => if (X.placement s.read.guest).image s.original=x then s.increment r else 0) := by
  induction L with
  | nil => rfl
  | cons s K ih =>
    simp only [bookAt,updated,ih,mass,List.map_cons,List.sum_cons]
    rw [Nat.add_comm]
    by_cases eq : x=(X.placement s.read.guest).image s.original
    · simp [eq]
    · have flip : (X.placement s.read.guest).image s.original≠x := fun z => eq z.symm
      simp [eq,flip]

private theorem post_children_book_fixed (L : List (Task F 21 3)) (actual : A.Native ip L) :
    L.map (A.bookedTask ip)=L := by
  apply Eq.trans _ (List.map_id L)
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,um,rfl⟩ := actual s sm
  rfl

theorem true_child_fee (X : Ledger F 3) (L : List (Task F 21 3)) (x : Fin b) :
    (A.childBook X L x:Rat)≤(R:Rat)^4*(A.goodBook X L (fun _ => true) x:Rat)+
      (bookAt X.block (L.map (A.bookedTask ip)) 1 x:Rat) := by
  let g (s : Task F 21 3) :=
    if A.goodFlagNative s && decide ((X.block.placement s.read.guest).image s.original=x)
    then tipCount (F s.read.guest) s.original else 0
  let c (s : Task F 21 3) := if (X.block.placement s.read.guest).image s.original=x then
    A.childCharge s.read.guest s.original else 0
  let bad (s : Task F 21 3) := if (X.block.placement s.read.guest).image s.original=x then
    (A.bookedTask ip s).increment 1 else 0
  have use : bookAt X.block (L.map (A.bookedTask ip)) 1 x=mass L bad := by
    rw [book_charge_address]
    simp only [mass,List.map_map,Function.comp_def]
    rfl
  have cgood (s : Task F 21 3) (yes : A.goodFlagNative s=true) :
      (A.childCharge s.read.guest s.original:Rat)≤(R:Rat)^4*(tipCount (F s.read.guest) s.original:Rat) := by
    rw [A.child_charge_cast]
    exact (of_decide_eq_true yes).2
  have cbook (s : Task F 21 3) :
      (A.bookedTask ip s).increment 1=if A.goodFlagNative s then 0 else A.childCharge s.read.guest s.original := by
    simp only [bookedTask,postTask,show (1:Fin 3)≠0 by decide, ↓reduceIte,goodFlagNative,childCharge]
    rfl
  have total := rowMass_le L (fun s => (c s:Rat)) (fun s => (R:Rat)^4*(g s:Rat)+(bad s:Rat))
    (fun s _ => by
      by_cases here : (X.block.placement s.read.guest).image s.original=x
      · cases yes : A.goodFlagNative s
        · simp [c,g,bad,here,yes,cbook,Rat.mul_zero,Rat.zero_add]
        · simpa [c,g,bad,here,yes,cbook,Rat.add_zero] using cgood s yes
      · simp [c,g,bad,here,Rat.zero_add,Rat.mul_zero])
  rw [rowMass_add,rowMass_scale,rowMass_nat,rowMass_nat,rowMass_nat] at total
  rw [use]
  exact total

private theorem sample_good_book
    {Q : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X) (x : Fin b) :
    A.goodBook X A.tasks (fun _ => true) x=X.usage 1 x := by
  rw [native_trace_actual_charge sample 1 x]
  change mass _ _=0+_
  rw [Nat.zero_add]
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro s sm
  obtain ⟨i,u,um,rfl⟩ := (A.task_iff s).mp sm
  have ne : (1:Fin 3)≠0 := by decide
  by_cases addr : (X.block.placement i).image u=x <;>
  cases goodNow : good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u <;>
    simp [goodFlagNative,task,sampleTask,read,ne,goodNow,addr]

/-- Actual cumulative future-child charges at a physical host,
including every sample and later native vertex. The large slack
covers deterministic and stopped weighted ordinary rows together.
Seed-owned rows are intentionally not included. -/
theorem paid_children_native
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp (.owners C.owners) (A.carriedLedger ip X) L pt E)
    (actual : A.Native ip L) (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R)
    (ρtiny : ρ≤(1:Rat)/2000) (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (bad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) E.usage)
    (good : ∀ x,(A.goodBook E L (fun _ => true) x:Rat)≤59999*exactMean F)
    (x : Fin b) :
    (A.childBook X A.tasks x:Rat)+(A.childBook E L x:Rat)≤(R:Rat)^5*exactMean F := by
  have init := A.true_child_fee ip X A.tasks x
  have fin := A.true_child_fee ip E L x
  rw [post_children_book_fixed A ip L actual,book_charge_address] at fin
  have cg := congrArg (fun n : Nat => (n:Rat)) (native_trace_actual_charge post 1 x)
  push_cast at cg
  change _=(bookAt X.block (A.tasks.map (A.bookedTask ip)) 1 x:Rat)+_ at cg
  rw [A.sample_good_book sample] at init
  have tg := A.actual_sample_cap sample t0 T0 ρtiny core tip x
  have gp := good x
  have both := Rat.mul_le_mul_of_nonneg_left (show
    (X.usage 1 x:Rat)+(A.goodBook E L (fun _ => true) x:Rat)≤60000*exactMean F by grind)
    (Rat.pow_nonneg (n:=4) (Rat.natCast_nonneg (a:=R)))
  rw [Rat.mul_add] at both
  have bd := Rat.natCast_le_natCast.mpr (bad x).2.1
  push_cast at bd
  have flo (t : Rat) (tNN : 0≤t) : (floorCap t:Rat)≤t := by
    have f : (0:Int)≤t.floor := Rat.le_floor_iff.mpr (by simpa using tNN)
    unfold floorCap
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg f]
    exact Rat.floor_le _
  have h0 := Rat.le_of_lt t0
  have f1 := flo (10000000*exactMean F) (Rat.mul_nonneg (by decide +kernel) h0)
  have f2 := flo ((101:Rat)/100*exactMean F) (Rat.mul_nonneg (by decide +kernel) h0)
  have rb : (100000000:Rat)≤(R:Rat)^4 := by
    have q := Nat.le_trans (by decide +kernel : 100000000≤1000000^4) (Nat.pow_le_pow_left big 4)
    have p := Rat.natCast_le_natCast.mpr q
    push_cast at p
    exact p
  have cm := Rat.mul_le_mul_of_nonneg_right rb h0
  have ab : (60001:Rat)*(R:Rat)^4≤(R:Rat)^5 := by
    have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show 60001≤R by omega))
      (Rat.pow_nonneg (n:=4) (Rat.natCast_nonneg (a:=R)))
    rw [show (R:Rat)^5=(R:Rat)^4*(R:Rat) from Rat.pow_succ _ 4,Rat.mul_comm ((R:Rat)^4)]
    exact h
  have pay := Rat.mul_le_mul_of_nonneg_right ab h0
  grind


noncomputable def residentOriginals (S : State F) (x : Fin b) : List (PrefixBills.OriginalId F) :=
  (List.finRange b).flatMap fun i => (S.liveAt x i).map (Sigma.mk i)

theorem resident_original_iff (S : State F) (x : Fin b) (s : PrefixBills.OriginalId F) :
    s∈residentOriginals S x↔s.2∈S.live s.1 ∧ (S.placement s.1).image s.2=x := by
  obtain ⟨i,u⟩ := s
  unfold residentOriginals State.liveAt
  constructor
  · intro seen
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp seen
    obtain ⟨v,vh,eq⟩ := List.mem_map.mp h
    have same := Sigma.mk.inj eq
    have first := same.1
    subst j
    have e := eq_of_heq same.2
    subst v
    exact ⟨(List.mem_filter.mp vh).1,of_decide_eq_true (List.mem_filter.mp vh).2⟩
  · intro h
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
      ⟨u,List.mem_filter.mpr ⟨h.1,decide_eq_true h.2⟩,rfl⟩⟩

theorem resident_original_nd (S : State F) (x : Fin b) : (residentOriginals S x).Nodup := by
  unfold residentOriginals
  change List.Pairwise (fun a b => a≠b) _
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    exact List.Pairwise.map _ (fun _ _ no eq => no (eq_of_heq (Sigma.mk.inj eq).2)) ((S.distinct i).filter _)
  · apply (List.nodup_finRange b).imp
    intro i j ne s sm t tm eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp sm
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp tm
    exact ne (congrArg Sigma.fst eq)

def seedOriginal (s : PrefixBills.OriginalId F) : Prop := s.2∈C.initial.live s.1

noncomputable instance (s : PrefixBills.OriginalId F) : Decidable (seedOriginal (C:=C) s) :=
  inferInstanceAs (Decidable (s.2∈C.initial.live s.1))

private theorem original_at_seed (x : Fin b) (s : PrefixBills.OriginalId F)
    (live : s∈residentOriginals C.initial x) : s.1∈C.owners x := by
  obtain ⟨i,u⟩ := s
  obtain ⟨inseed,atX⟩ := (resident_original_iff C.initial x ⟨i,u⟩).mp live
  by_cases owner : ∃ o,C.labels.name o=i
  · obtain ⟨o,name⟩ := owner
    subst i
    have occ : x∈C.initial.occupied (C.labels.name o) := List.mem_map.mpr ⟨u,inseed,atX⟩
    have h : x∈(C.labels.initial C.design C.supply).occupied (C.labels.name o) := occ
    change C.labels.name o∈(row C.design.trace x).map C.labels.name
    exact List.mem_map.mpr ⟨o,(C.labels.initial_occupied C.design C.supply o x).mp h,rfl⟩
  · have diff : i∉C.labels.all := fun h => owner ((C.labels.all_iff _).mp h)
    change u∈(C.labels.initial C.design C.supply).live i at inseed
    rw [C.labels.initial_other C.design C.supply i diff] at inseed
    exact False.elim (List.not_mem_nil inseed)

private theorem seed_at_host_count (x : Fin b) :
    (residentOriginals C.initial x).length≤8 := by
  let L := residentOriginals C.initial x
  have nd : (L.map Sigma.fst).Nodup := by
    apply List.Pairwise.map _ _ (List.Pairwise.and_mem.mp (resident_original_nd C.initial x))
    intro s w h eq
    obtain ⟨hs,hw,ne⟩ := h
    have p := (resident_original_iff C.initial x s).mp hs
    have q := (resident_original_iff C.initial x w).mp hw
    apply ne
    obtain ⟨i,u⟩ := s
    obtain ⟨j,v⟩ := w
    change i=j at eq
    subst j
    have e := (C.initial.placement i).injectiveOn p.1 q.1 (p.2.trans q.2.symm)
    cases e
    rfl
  have sub : (L.map Sigma.fst)⊆C.owners x := by
    intro j jm
    obtain ⟨s,sm,rfl⟩ := List.mem_map.mp jm
    exact original_at_seed (C:=C) x s sm
  have h := nd.length_le_of_subset sub
  have e : (C.owners x).length=8 := C.labels.roster_count C.design x
  rw [List.length_map,e] at h
  exact h


noncomputable def residentChildBudget (s : PrefixBills.OriginalId F) : Rat :=
  if seedOriginal (C:=C) s then (101:Rat)/100*exactMean F else (A.childCharge s.1 s.2:Rat)

private theorem joined_ids
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp (.owners C.owners) (A.carriedLedger ip X) L pt E) :
    (A.tasks.map PrefixBills.id++L.map PrefixBills.id).Nodup := by
  refine List.nodup_append.mpr ⟨PrefixBills.ids_nodup sample,PrefixBills.ids_nodup post,?_⟩
  intro s sm v vm eq
  obtain ⟨k,km,rfl⟩ := List.mem_map.mp sm
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp vm
  have live := run_task_live sample k km
  have no := post.no_seed_task j jm
  let Seen (s : PrefixBills.OriginalId F) := s.2∈X.block.live s.1
  have good : Seen (PrefixBills.id k) := live
  exact no (Eq.mp (congrArg Seen eq) good)

private theorem keepMap_child (E : Ledger F 3) (p : List (Task F 21 3)) (x : Fin b) :
    rowMass (p.map PrefixBills.id)
      (fun s => if (E.block.placement s.1).image s.2=x then (A.childCharge s.1 s.2:Rat) else 0)=
      (A.childBook E p x:Rat) := by
  rw [rowMass_map]
  unfold childBook
  rw [←rowMass_nat]
  apply rowMass_congr
  intro s _
  change (if (E.block.placement s.read.guest).image s.original=x then
    (A.childCharge s.read.guest s.original:Rat) else 0)=_
  split <;> simp

/-- All final resident child credits at a fixed host are bounded by
the actual carried native child bank plus the eight original seeds.
No large (T^2) error, and no independent host allocation. -/
theorem resident_child_budget_paid
    {Qs Qp : SampleFactorial.PoolLayout b 21} {X E : Ledger F 3}
    {st pt : List (Fin b)} {L : List (Task F 21 3)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp (.owners C.owners) (A.carriedLedger ip X) L pt E)
    (actual : A.Native ip L) (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R)
    (ρtiny : ρ≤(1:Rat)/2000) (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (bad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) E.usage)
    (good : ∀ x,(A.goodBook E L (fun _ => true) x:Rat)≤59999*exactMean F)
    (x : Fin b) :
    rowMass (residentOriginals E.block x) A.residentChildBudget≤(K R:Rat)*exactMean F := by
  let rows := residentOriginals E.block x
  let seed := rows.filter (fun s => decide (seedOriginal (C:=C) s))
  let newer := rows.filter (fun s => !decide (seedOriginal (C:=C) s))
  let planted := A.tasks.map PrefixBills.id++L.map PrefixBills.id
  let fee (s : PrefixBills.OriginalId F) :=
    if (E.block.placement s.1).image s.2=x then (A.childCharge s.1 s.2:Rat) else 0
  have nd := resident_original_nd E.block x
  have sn : seed.Nodup := nd.filter _
  have nn : newer.Nodup := nd.filter _
  have full : planted.Nodup := A.joined_ids ip sample post
  have sc : seed⊆residentOriginals C.initial x := by
    intro s sm
    obtain ⟨live,isSeed⟩ := List.mem_filter.mp sm
    have h : s.2∈C.initial.live s.1 := of_decide_eq_true isSeed
    have cur := (resident_original_iff E.block x s).mp live
    have old := (sample.keeps_original.trans post.keeps_original s.1 s.2 h).2
    exact (resident_original_iff C.initial x s).mpr ⟨h,old.symm.trans cur.2⟩
  have qc : newer⊆planted := by
    intro s sm
    obtain ⟨live,no⟩ := List.mem_filter.mp sm
    have h : s.2∉C.initial.live s.1 := by
      intro p
      have bit : decide (seedOriginal (C:=C) s)=true := decide_eq_true p
      change (!decide (seedOriginal (C:=C) s))=true at no
      rw [bit] at no
      contradiction
    have cur := (resident_original_iff E.block x s).mp live
    by_cases before : s.2∈X.block.live s.1
    · obtain ⟨p,pm,eq,what⟩ := sample.new_original_has_task s.1 s.2 before h
      have id : PrefixBills.id p=s := by
        obtain ⟨i,u⟩ := s
        change p.read.guest=i at eq
        cases eq
        exact congrArg (Sigma.mk p.read.guest) what
      exact List.mem_append_left _ (List.mem_map.mpr ⟨p,pm,id⟩)
    · obtain ⟨p,pm,eq,what⟩ := post.new_original_has_task s.1 s.2 cur.1 before
      have id : PrefixBills.id p=s := by
        obtain ⟨i,u⟩ := s
        change p.read.guest=i at eq
        cases eq
        exact congrArg (Sigma.mk p.read.guest) what
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p,pm,id⟩)
  have seedBound := Nat.le_trans (sn.length_le_of_subset sc) (seed_at_host_count (C:=C) x)
  have bySeed : rowMass seed A.residentChildBudget≤8*((101:Rat)/100*exactMean F) := by
    have eq (s : PrefixBills.OriginalId F) (sm : s∈seed) :
        A.residentChildBudget s=(101:Rat)/100*exactMean F := by
      have a : seedOriginal (C:=C) s := of_decide_eq_true (List.mem_filter.mp sm).2
      unfold residentChildBudget
      rw [ite_eq_left a]
    rw [rowMass_congr _ _ _ eq,rowMass_const]
    rw [Rat.mul_comm (8:Rat)]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr seedBound)
      (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤101/100) (Rat.le_of_lt t0))
  have byPost : rowMass newer A.residentChildBudget≤rowMass planted fee := by
    have eq (s : PrefixBills.OriginalId F) (sm : s∈newer) : A.residentChildBudget s=fee s := by
      have m := List.mem_filter.mp sm
      have live := (resident_original_iff E.block x s).mp m.1
      have no : ¬seedOriginal (C:=C) s := by
        intro p
        have bit : decide (seedOriginal (C:=C) s)=true := decide_eq_true p
        have n := m.2
        rw [bit] at n
        contradiction
      change (if seedOriginal (C:=C) s then _ else _)=if (E.block.placement s.1).image s.2=x then _ else _
      rw [ite_eq_right no,ite_eq_left live.2]
    rw [rowMass_congr _ _ _ eq]
    exact SiteInventory.mass_subset nn full qc fee (fun s _ => by unfold fee; split; exact Rat.natCast_nonneg; decide)
  have histories : rowMass planted fee=(A.childBook X A.tasks x:Rat)+(A.childBook E L x:Rat) := by
    unfold planted
    have spl : rowMass (A.tasks.map PrefixBills.id++L.map PrefixBills.id) fee=
        rowMass (A.tasks.map PrefixBills.id) fee+rowMass (L.map PrefixBills.id) fee := by
      simp [rowMass,List.sum_append]
    rw [spl]
    have kept : rowMass (A.tasks.map PrefixBills.id) fee=
      rowMass (A.tasks.map PrefixBills.id) (fun s => if (X.block.placement s.1).image s.2=x then
        (A.childCharge s.1 s.2:Rat) else 0) := by
      apply rowMass_congr
      intro s sm
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp sm
      have atX := (post.keeps_original _ _ (run_task_live sample t tm)).2
      change (if (E.block.placement t.read.guest).image t.original=x then _ else _)=
        (if (X.block.placement t.read.guest).image t.original=x then _ else _)
      rw [atX]
      rfl
    rw [kept,A.keepMap_child X A.tasks x,A.keepMap_child E L x]
  have all := A.paid_children_native ip sample post actual t0 T0 big ρtiny core tip bad good x
  have together := rowMass_partition rows (fun s => decide (seedOriginal (C:=C) s)) A.residentChildBudget
  have Rgt : (10:Rat)≤(R:Rat)^5 := by
    have a := Nat.le_trans (by decide +kernel : 10≤1000000^5) (Nat.pow_le_pow_left big 5)
    have c := Rat.natCast_le_natCast.mpr a
    push_cast at c
    exact c
  have rp : (R:Rat)^5+(R:Rat)^5≤(K R:Rat) := by
    have v := Nat.mul_le_mul_left (R^5) (show 2≤R by omega)
    have total : R^5*2≤K R := Nat.le_trans v (Nat.pow_le_pow_right (by omega) (by decide : 6≤10))
    have cast := Rat.natCast_le_natCast.mpr total
    push_cast at cast
    grind
  have pay := Rat.mul_le_mul_of_nonneg_right rp (Rat.le_of_lt t0)
  have seedPay := Rat.mul_le_mul_of_nonneg_right Rgt (Rat.le_of_lt t0)
  change rowMass rows A.residentChildBudget=rowMass seed A.residentChildBudget+rowMass newer A.residentChildBudget at together
  change rowMass rows A.residentChildBudget≤_
  rw [together]
  grind


private noncomputable def parentDue (r : PrefixBills.OriginalId F) (s : Task F 21 3) : Rat :=
  if eq : s.read.guest=r.1 then
    if seedOriginal (C:=C) r ∨ (eq ▸ s.original)∈children (F r.1) (A.root r.1) (C.initial.live r.1) r.2
    then (tipCount (F s.read.guest) s.original:Rat) else 0
  else 0

private theorem parent_due_nonneg (r : PrefixBills.OriginalId F) (s : Task F 21 3) :
    0≤A.parentDue r s := by
  unfold parentDue
  split <;> first | decide | split <;> first | exact Rat.natCast_nonneg | decide

private theorem parent_due_bill (r : PrefixBills.OriginalId F)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    rowMass (A.postTasks ip) (A.parentDue r)≤A.residentChildBudget r := by
  obtain ⟨i,u⟩ := r
  let w (v : Fin (F i).order) := (tipCount (F i) v:Rat)
  let allowed (v : Fin (F i).order) := seedOriginal (C:=C) ⟨i,u⟩ ∨
    v∈children (F i) (A.root i) (C.initial.live i) u
  let costs := rowMass (A.laterSites i) (fun v => if allowed v then w v else 0)
  have exactSum : rowMass (A.postTasks ip) (A.parentDue ⟨i,u⟩)=costs := by
    unfold postTasks
    rw [SampleFactorial.rowMass_flatMap]
    have formula (j : Fin b) :
        rowMass ((A.laterSites j).map (A.postTask ip j)) (A.parentDue ⟨i,u⟩)=
          if i=j then costs else 0 := by
      rw [rowMass_map]
      by_cases e : j=i
      · subst j
        rw [ite_eq_left rfl]
        apply rowMass_congr
        intro v _
        unfold parentDue
        rw [dite_eq_left (show (A.postTask ip i v).read.guest=i from rfl)]
        rfl
      · rw [ite_eq_right (fun q => e q.symm)]
        change (rowMass (A.laterSites j) fun v => A.parentDue ⟨i,u⟩ (A.postTask ip j v))=0
        rw [rowMass_congr _ _ (fun _ => 0) (fun v _ => by
          unfold parentDue
          have no : (A.postTask ip j v).read.guest≠(⟨i,u⟩ : PrefixBills.OriginalId F).fst := e
          rw [dite_eq_right no]),rowMass_const,Rat.zero_mul]
    rw [rowMass_congr _ _ _ (fun j _ => formula j),rowMass_point _ (List.nodup_finRange _),
      ite_eq_left (List.mem_finRange _)]
  rw [exactSum]
  have ordND := order_distinct (F i) (A.root i) (C.initial.live i)
  rw [←A.full_order i,List.nodup_append] at ordND
  by_cases init : seedOriginal (C:=C) (⟨i,u⟩ : PrefixBills.OriginalId F)
  · have q := SiteInventory.mass_subset ordND.2.1 ((List.nodup_finRange _).filter _)
      (fun v vz => ((order_iff _ _ _ _).mp ((A.later_site i v).mp vz).1).1)
      w (fun _ _ => Rat.natCast_nonneg)
    have f := tip_partition (F i) (sizes i)
    have s : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
    change rowMass (A.laterSites i) w≤rowMass (F i).coreLabels (fun v => (tipCount (F i) v:Rat)) at q
    rw [rowMass_nat (F i).coreLabels] at q
    have all := Rat.le_trans q (Rat.le_trans (Rat.natCast_le_natCast.mpr s) (upper i))
    unfold costs allowed residentChildBudget
    rw [ite_eq_left init]
    simpa only [init,true_or,ite_true] using all
  · unfold costs
    have coeff (v : Fin (F i).order) (_ : v∈A.laterSites i) :
        (if allowed v then w v else 0)=(if decide (allowed v) then w v else 0) := by simp
    rw [rowMass_congr _ _ _ coeff,←rowMass_filter]
    have subset : (A.laterSites i).filter (fun v => decide (allowed v))⊆
        children (F i) (A.root i) (C.initial.live i) u := fun v vm =>
      (of_decide_eq_true (List.mem_filter.mp vm).2).resolve_left init
    have charge := SiteInventory.mass_subset (ordND.2.1.filter _) (children_nd _ _ _ _) subset
      w (fun _ _ => Rat.natCast_nonneg)
    unfold residentChildBudget
    rw [ite_eq_right init,A.child_charge_cast]
    exact charge

private theorem entered_keeps_original
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {dummy : Fin b}
    {stop : Ledger F 3→Bool} {policy : Policy P mode F 3}
    {S : Ledger F 3} {L : List (Task F 21 3)} {Q : Weighted.Run b L.length}
    (D : Walk P mode dummy stop policy S L Q) (word : List (Fin b)) (reach : Q.Reached word) :
    ∀ e∈D.entered word,e.base.before.block.KeepsOriginal (D.realized word).block := by
  induction D generalizing word with
  | finish | frozen => simp [Walk.entered]
  | move S s L alive ok row sound futures rest ih =>
    cases reach with
    | @step _ _ _ _ _ x tr goes =>
      simp only [Walk.entered,Walk.realized,dite_eq_left x.property,List.mem_cons]
      intro e em
      rcases em with same | tail
      · subst e
        exact (one P mode S s ok (row.lift x)).recorded.keepsOriginal.trans
          ((rest x).keeps_original tr goes)
      · exact ih x tr goes e tail

open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells

noncomputable def actualTypeCharge (take : Task F 21 3→Bool)
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {policy : Policy P mode F 3}
    (v : Entered policy) : Charge F :=
  ⟨v.base.before.block,v.base.task.read.guest,v.base.task.original,
    if take v.base.task then (tipCount (F v.base.task.read.guest) v.base.task.original:Rat) else 0,
    by split; exact Rat.natCast_nonneg; decide⟩

/-- The sum of all actual entered selected predecessor fees at a
fixed host is bounded by its native resident child inventory.
No per-row estimate has been multiplied by a guessed count. -/
theorem actual_type_predecessor_mass (take : Task F 21 3→Bool)
    {Qs P : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {tiny : Bool} {dummy : Fin b} {policy : Policy P (.owners C.owners) F 3}
    (D : Walk.Certified (P:=P) (m:=.owners C.owners) (a:=dummy) (stop:=A.nativeStop ip tiny)
      (policy:=policy) (A.PolicyInvariant ip P X tiny) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word) (x : Fin b)
    (t0 : 0<exactMean F) (b0 : 0<b) (ρsmall : ρ≤(1:Rat)/2)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    rowMass (D.walk.entered word) (fun v => (actualTypeCharge take v).predecessorFee x)≤
      rowMass (residentOriginals (D.walk.realized word).block x) A.residentChildBudget := by
  let E := D.walk.realized word
  let rows := residentOriginals E.block x
  have bound (v : Entered policy) (vm : v∈D.walk.entered word) :
      (actualTypeCharge take v).predecessorFee x≤rowMass rows (fun r => A.parentDue r v.base.task) := by
    have q := rowMass_le rows (fun _ => 0) (fun r => A.parentDue r v.base.task)
      (fun r _ => A.parent_due_nonneg r v.base.task)
    rw [rowMass_const,Rat.zero_mul] at q
    change (if x∈v.base.before.block.predecessorNames v.base.task.read.guest v.base.task.original then
      (if take v.base.task then (tipCount (F v.base.task.read.guest) v.base.task.original:Rat) else 0)
      else 0)≤_
    split
    · rename_i present
      split
      · rename_i ord
        obtain ⟨left,inv,_⟩ := D.entered_at word reach v vm
        obtain ⟨done,history,split,kept⟩ := inv
        have listed : v.base.task∈A.postTasks ip := split ▸ List.mem_append_right _ List.mem_cons_self
        have actual := A.actual_post_prefix ip (fun s (sm : s∈done) => split ▸ List.mem_append_left _ sm)
        have tr := (A.guarded_good_prefix_caps ip kept actual sizes upper tip t0 b0 ρsmall).1
        obtain ⟨i,u,um,eq⟩ := (A.post_task_iff ip v.base.task).mp listed
        have atTask : A.postTasks ip=done++A.postTask ip i u::left := eq ▸ split
        have pred : x∈v.base.before.block.predecessorNames i u := by
          change x∈v.base.before.block.predecessorNames v.base.task.read.guest v.base.task.original at present
          rw [eq] at present
          exact present
        obtain ⟨parent,pm,ad,addr⟩ := (v.base.before.block.predecessor_names_iff i u x).mp pred
        let r : PrefixBills.OriginalId F := ⟨i,parent⟩
        have paid := A.predecessor_is_real_child ip sample tr i u atTask parent pm ad
        have same := entered_keeps_original D.walk word reach v vm i parent pm
        have old : r∈rows := (resident_original_iff E.block x r).mpr ⟨same.1,same.2.trans addr⟩
        have m := DiffuseOwner.test_not_too_large rows (fun r => A.parentDue r v.base.task)
          (fun r _ => A.parent_due_nonneg r v.base.task) r old
        have eqF : A.parentDue r v.base.task=(tipCount (F v.base.task.read.guest) v.base.task.original:Rat) := by
          rw [eq]
          unfold parentDue
          rw [dite_eq_left (show (A.postTask ip i u).read.guest=i from rfl)]
          change (if seedOriginal (C:=C) r ∨ u∈children (F i) (A.root i) (C.initial.live i) parent then
            (tipCount (F i) u:Rat) else 0)=(tipCount (F i) u:Rat)
          rw [ite_eq_left (show seedOriginal (C:=C) r ∨ u∈children (F i) (A.root i) (C.initial.live i) parent from paid)]
        rw [eqF] at m
        exact m
      · exact q
    · exact q
  have cmp := rowMass_le (D.walk.entered word) _ _ bound
  rw [MaskGram.rowMass_swap] at cmp
  apply Rat.le_trans cmp
  apply rowMass_le rows _ _
  intro r _
  exact Rat.le_trans
    (D.walk.entered_task_upper word reach (A.parentDue r) (fun s _ => A.parent_due_nonneg r s))
    (A.parent_due_bill ip r sizes upper)


noncomputable def actualOrdinaryCharge
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {policy : Policy P mode F 3}
    (v : Entered policy) : Charge F :=
  actualTypeCharge A.ordinaryFlag v

theorem actual_predecessor_mass
    {Qs P : SampleFactorial.PoolLayout b 21} {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace Qs (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {tiny : Bool} {dummy : Fin b} {policy : Policy P (.owners C.owners) F 3}
    (D : Walk.Certified (P:=P) (m:=.owners C.owners) (a:=dummy) (stop:=A.nativeStop ip tiny)
      (policy:=policy) (A.PolicyInvariant ip P X tiny) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word) (x : Fin b)
    (t0 : 0<exactMean F) (b0 : 0<b) (ρsmall : ρ≤(1:Rat)/2)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F) :
    rowMass (D.walk.entered word) (fun v => (A.actualOrdinaryCharge v).predecessorFee x)≤
      rowMass (residentOriginals (D.walk.realized word).block x) A.residentChildBudget := by
  exact A.actual_type_predecessor_mass ip A.ordinaryFlag sample D word reach x t0 b0 ρsmall sizes upper tip

theorem live_core_model_degree (S : State F) (paid : S.Reserved) (unique : S.DistinctOriginal)
    (all : ∀ i,(S.live i).Perm (F i).coreLabels) (two : ∀ i,2≤(F i).coreCount) (x : Fin b) :
    (S.usersOf x).length≤S.used.degree x := by
  have exists_neighbor (i : Fin b) (im : i∈S.usersOf x) :
      ∃ y∈S.usedNeighbors x,∃ o : Leaf.Occurrence F,
        o.1=i ∧ o∈Leaf.occurrences F ∧ S.IsInternal o ∧ S.hostName o=Orientation.name (x,y) := by
    obtain ⟨u,um,atX⟩ := List.mem_map.mp ((S.users_iff x i).mp im)
    have uc := (all i).mem_iff.mp um
    have many : 0<((F i).coreLabels.erase u).length := by
      rw [List.length_erase_of_mem uc]
      change 0<(F i).coreCount-1
      have h := two i
      omega
    obtain ⟨v,vm⟩ := List.length_pos_iff_exists_mem.mp many
    have nd : (F i).coreLabels.Nodup := (List.nodup_finRange _).filter _
    have ne : v≠u := fun e => nd.not_mem_erase (e ▸ vm)
    obtain ⟨p⟩ := (F i).core_connected uc (List.mem_of_mem_erase vm)
    cases path : p.tail with
    | nil =>
      have e : u=v := by simpa [path] using p.endpoint
      exact False.elim (ne e.symm)
    | cons z zs =>
      have walk := p.isWalk
      rw [path] at walk
      obtain ⟨ad,_,zc⟩ := ((F i).graph.adj_induce (F i).coreLabels).mp walk.1
      have zl := (all i).mem_iff.mpr zc
      let y := (S.placement i).image z
      have adj : S.used.Adj x y := atX ▸ paid i u z um zl ad
      obtain ⟨f,fm,dir⟩ := ad
      let o : Leaf.Occurrence F := ⟨i,f⟩
      have proof : S.IsInternal o ∧ S.hostName o=Orientation.name (x,y) := by
        rcases dir with ⟨lo,hi⟩ | ⟨hi,lo⟩
        · exact ⟨⟨lo ▸ um,hi ▸ zl⟩,by
            change Orientation.name ((S.placement i).image f.low,(S.placement i).image f.high)=_
            rw [←lo,←hi,atX]⟩
        · exact ⟨⟨lo ▸ zl,hi ▸ um⟩,by
            change Orientation.name ((S.placement i).image f.low,(S.placement i).image f.high)=_
            rw [←lo,←hi,atX]
            exact Orientation.name_swap (x,y)⟩
      exact ⟨y,(S.used_neighbors_iff x y).mpr adj,o,rfl,Leaf.occurs_iff.mpr fm,proof.1,proof.2⟩
  let f (i : {i // i∈S.usersOf x}) := Classical.choose (exists_neighbor i.val i.property)
  have data (i : {i // i∈S.usersOf x}) :=
    Classical.choose_spec (exists_neighbor i.val i.property)
  have inj {i j : {i // i∈S.usersOf x}} (eq : f i=f j) : i=j := by
    obtain ⟨_,a,ai,af,al,ah⟩ := data i
    obtain ⟨_,b,bj,bf,bl,bh⟩ := data j
    change S.hostName a=Orientation.name (x,f i) at ah
    change S.hostName b=Orientation.name (x,f j) at bh
    have same := unique a b af bf al bl (ah.trans ((congrArg (fun z => Orientation.name (x,z)) eq).trans bh.symm))
    exact Subtype.ext (ai.symm.trans ((congrArg Sigma.fst same).trans bj))
  have users : (S.usersOf x).Nodup := (List.nodup_finRange _).filter _
  have att : (S.usersOf x).attach.Nodup := by
    have keep : ((S.usersOf x).attach.map Subtype.val).Nodup := by simpa only [List.attach_map_subtype_val] using users
    exact List.Pairwise.of_map Subtype.val (fun _ _ h e => h (congrArg Subtype.val e)) keep
  have nd : ((S.usersOf x).attach.map f).Nodup := List.Pairwise.map f (fun _ _ no eq => no (inj eq)) att
  have sub : (S.usersOf x).attach.map f⊆S.usedNeighbors x := fun y h => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact (data i).1
  have k := nd.length_le_of_subset sub
  rw [List.length_map,List.length_attach] at k
  exact Nat.le_trans k (S.used_neighbors_degree_bound x)

theorem true_guest_bill (i : Fin b)
    (size : 2≤(F i).size) (upper : ((F i).size:Rat)≤(101:Rat)/100*exactMean F) :
    rowMass (A.postTasks ip) (fun s => if s.read.guest=i then (tipCount (F s.read.guest) s.original:Rat) else 0)≤
      (101:Rat)/100*exactMean F := by
  let w (v : Fin (F i).order) := (tipCount (F i) v:Rat)
  unfold postTasks
  rw [SampleFactorial.rowMass_flatMap]
  have one (j : Fin b) :
      (rowMass ((A.laterSites j).map (A.postTask ip j)) fun s =>
        if s.read.guest=i then (tipCount (F s.read.guest) s.original:Rat) else 0)=
      (if i=j then rowMass (A.laterSites i) w else 0) := by
    rw [rowMass_map]
    by_cases same : j=i
    · subst j
      rw [ite_eq_left rfl]
      apply rowMass_congr
      intro v _
      change (if i=i then w v else 0)=w v
      rw [ite_eq_left rfl]
    · rw [ite_eq_right (fun e => same e.symm)]
      have z (v : Fin (F j).order) (_ : v∈A.laterSites j) :
          (if (A.postTask ip j v).read.guest=i then
            (tipCount (F (A.postTask ip j v).read.guest) (A.postTask ip j v).original:Rat) else 0)=0 := by
        change (if j=i then _ else 0)=0
        rw [ite_eq_right same]
      rw [rowMass_congr _ _ _ z,rowMass_const,Rat.zero_mul]
  rw [rowMass_congr _ _ _ (fun j _ => one j),rowMass_point _ (List.nodup_finRange _),
    ite_eq_left (List.mem_finRange _)]
  have nd := order_distinct (F i) (A.root i) (C.initial.live i)
  rw [←A.full_order i,List.nodup_append] at nd
  have q := SiteInventory.mass_subset nd.2.1 ((List.nodup_finRange _).filter _)
      (fun v vz => ((order_iff _ _ _ _).mp ((A.later_site i v).mp vz).1).1)
      w (fun _ _ => Rat.natCast_nonneg)
  have f := tip_partition (F i) size
  have z : mass (F i).coreLabels (tipCount (F i))≤(F i).size := by omega
  change rowMass (A.laterSites i) w≤rowMass (F i).coreLabels (fun v => (tipCount (F i) v:Rat)) at q
  rw [rowMass_nat (F i).coreLabels] at q
  exact Rat.le_trans q (Rat.le_trans (Rat.natCast_le_natCast.mpr z) upper)


noncomputable def nativeMissed
    {P : SampleFactorial.PoolLayout b 21} {mode : Mode b} {policy : Policy P mode F 3}
    (x : Fin b) (v : Entered policy) : Rat :=
  if x∈options P mode v.base.before v.base.task then 0 else
  if P.allows v.base.task.read.guest v.base.task.read.pool x then
    A.normalizedOrdinary v.base.task/poolMass (P:=P) x else 0

theorem missed_good_banned
    {P : SampleFactorial.PoolLayout b 21} (m : Mode b) (S : Ledger F 3)
    (t : Task F 21 3) (vm : t∈A.postTasks ip) (g : A.goodFlagNative t=true)
    (x : Fin b) (entered : x∉options P m S t) (masked : P.allows t.read.guest t.read.pool x=true) :
    x∈S.block.coreBans t.read.guest t.original m := by
  obtain ⟨i,u,um,eq⟩ := (A.post_task_iff ip t).mp vm
  have empty : t.active=[] := by
    rw [eq] at g ⊢
    change good (F i) (A.root i) (C.initial.live i) (exactMean F/(T:Rat)) ((R:Rat)^4) u=true at g
    simp [postTask,g]
  have ban : x∈S.block.coreBans t.read.guest t.original m := by
    by_cases paid : x∈S.block.coreBans t.read.guest t.original m
    · exact paid
    · exfalso
      apply entered
      unfold options State.offered
      change x∈maskForest (t.base P) (S.block.coreBans t.read.guest t.original m++
        LoadCaps.guard S.usage t.active t.cap)
      rw [empty]
      change x∈maskForest (t.base P) (S.block.coreBans t.read.guest t.original m++[])
      rw [List.append_nil]
      exact mem_maskForest.mpr ⟨(t.base_condition P x).mpr masked,paid⟩
  exact ban

private theorem missed_charge_exactly_ordinary
    {P : SampleFactorial.PoolLayout b 21} {policy : Policy P (.owners C.owners) F 3}
    (t0 : 0<exactMean F) (v : Entered policy) (vm : v.base.task∈A.postTasks ip) (x : Fin b) :
    A.nativeMissed x v≤(A.actualOrdinaryCharge v).missedFee (.owners C.owners) x/
      (poolMass (P:=P) x*exactMean F) := by
  let m := Mode.owners C.owners
  let S := v.base.before
  let t := v.base.task
  let q := poolMass (P:=P) x
  have q0 := poolMass_pos (P:=P) x
  have inv0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos q0 t0))
  have nn : 0≤(A.actualOrdinaryCharge v).missedFee m x/(q*exactMean F) := by
    apply Rat.mul_nonneg _ inv0
    unfold Charge.missedFee
    split
    · exact (A.actualOrdinaryCharge v).nonneg
    · exact Rat.le_refl
  by_cases ord : A.ordinaryFlag t=true
  · change (if x∈options P m S t then 0 else
      if P.allows t.read.guest t.read.pool x then A.normalizedOrdinary t/q else 0)≤_
    by_cases entered : x∈options P m S t
    · rw [ite_eq_left entered]; exact nn
    · rw [ite_eq_right entered]
      by_cases masked : P.allows t.read.guest t.read.pool x=true
      · rw [ite_eq_left masked]
        have yes : t.original∈A.ordinarySites t.read.guest := of_decide_eq_true ord
        have g : A.goodFlagNative t=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp yes).2).2
        have ban := A.missed_good_banned ip m S t vm g x entered masked
        change A.normalizedOrdinary t/q≤
          (if x∈S.block.coreBans t.read.guest t.original m then
            (if A.ordinaryFlag t then (tipCount (F t.read.guest) t.original:Rat) else 0)
           else 0)/(q*exactMean F)
        unfold normalizedOrdinary
        rw [ite_eq_left ord,ite_eq_left ban,ite_eq_left ord]
        have h : (tipCount (F t.read.guest) t.original:Rat)/exactMean F/q=
          (tipCount (F t.read.guest) t.original:Rat)/(q*exactMean F) := by
          simp only [Rat.div_def,Rat.inv_mul_rev]
          rw [Rat.mul_assoc]
        rw [h]
        exact Rat.le_refl
      · rw [ite_eq_right masked]
        exact nn
  · have zero : A.normalizedOrdinary t=0 := by simp [normalizedOrdinary,ord]
    change (if x∈options P m S t then 0 else
      if P.allows t.read.guest t.read.pool x then A.normalizedOrdinary t/q else 0)≤_
    simpa only [zero,Rat.div_def,Rat.zero_mul,ite_self] using nn

/-- Physical lost weight from *any* selected sites, before normalization.
The terminal comparison uses this for the nonordinary good sites. -/
theorem compiled_native_fee_bound (take : Task F 21 3→Bool)
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {tiny : Bool} {dummy : Fin b} {policy : Policy (postLayout b large mask) (.owners C.owners) F 3}
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip tiny) (policy:=policy)
      (A.PolicyInvariant ip (postLayout b large mask) X tiny) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word)
    (safe : A.nativeStop ip tiny (D.walk.realized word)=false)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount) (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (x : Fin b) (micro : 1000*R^100*T≤cellSize b (label x)) :
    rowMass (D.walk.entered word) (fun v => (actualTypeCharge take v).missedFee (.owners C.owners) x)≤
      (cellSize b (label x):Rat)*exactMean F/(1000*(R:Rat)^40) := by
  let P := postLayout b large mask
  let m := Mode.owners C.owners
  let E := D.walk.realized word
  let q := cellSize b (label x)
  let L := D.walk.entered word
  let fees := L.map (actualTypeCharge take)
  have b0 : 0<b := by omega
  have scale : ρ≤(1:Rat)/2 := Rat.le_trans ρtiny (by decide +kernel)
  obtain ⟨left,hs,inv,ending⟩ := D.endpoint word reach
  have empty := ending.resolve_right (by rw [safe]; decide)
  obtain ⟨done,hist,split,kept⟩ := inv
  have whole : done=A.postTasks ip := by simpa [empty] using split.symm
  subst done
  have actual := A.actual_post_prefix ip (List.Subset.refl _)
  obtain ⟨tr,goodCaps⟩ := A.guarded_good_prefix_caps ip kept actual sizes upper tip t0 b0 scale
  have bad := A.local_caps_after_handover ip tr actual sizes upper core tip initialBad
  have good (x : Fin b) : (A.goodBook E (A.postTasks ip) (fun _ => true) x:Rat)≤59999*exactMean F := by
    have sum : A.goodBook E (A.postTasks ip) (fun _ => true) x=
      A.goodBook E (A.postTasks ip) A.ordinaryFlag x+
        A.goodBook E (A.postTasks ip) (fun s => !A.ordinaryFlag s) x := by
      unfold goodBook
      rw [←mass_add]
      apply congrArg (fun f => mass (A.postTasks ip) f)
      funext s
      cases h : A.ordinaryFlag s <;> simp [h]
    rw [sum,Rat.natCast_add]
    obtain ⟨a,c⟩ := goodCaps x
    have pos := Rat.le_of_lt t0
    grind
  have trace := A.post_schedule_covers_core ip sample tr
  have ⟨old,oldDistinct⟩ := sample.paid_originals C.safe_start.2.1 C.safe_start.2.2.1
  have ⟨paid,unique⟩ := tr.paid_originals old oldDistinct
  have deg := A.guarded_good_prefix_degree ip sample kept actual t0 T0 big ρtiny b0 sizes upper core tip initialBad
  have res := Nat.le_trans (live_core_model_degree E.block paid unique trace two x) (deg x)
  have occupied (i : Fin b) : (E.block.occupied i).length≤T := by
    unfold State.occupied
    rw [List.length_map,(trace i).length_eq]
    exact core i
  have mono (c : Charge F) (cm : c∈fees) : c.before.Extends E.block := by
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp cm
    exact D.walk.entered_extends word reach v vm
  have guests (i : Fin b) : rowMass fees (fun c => c.guestFee i)≤2*exactMean F := by
    rw [rowMass_map]
    let w (s : Task F 21 3) := if s.read.guest=i then (tipCount (F s.read.guest) s.original:Rat) else 0
    have byGuest := rowMass_le L (fun v => (actualTypeCharge take v).guestFee i) (fun v => w v.base.task) (fun v _ => by
      unfold Charge.guestFee
      change (if v.base.task.read.guest=i then
        (if take v.base.task then (tipCount (F v.base.task.read.guest) v.base.task.original:Rat) else 0)
        else 0)≤_
      by_cases ord : take v.base.task=true <;> by_cases same : v.base.task.read.guest=i <;>
        simp [w,ord,same,Rat.natCast_nonneg])
    have m := D.walk.entered_task_upper word reach w (fun s _ => by
      unfold w; split; exact Rat.natCast_nonneg; decide)
    have joint := Rat.le_trans byGuest (Rat.le_trans m (A.true_guest_bill ip i (sizes i) (upper i)))
    have pos := Rat.le_of_lt t0
    exact Rat.le_trans joint (by grind)
  have preds (y : Fin b) : rowMass fees (fun c => c.predecessorFee y)≤(K R:Rat)*exactMean F := by
    rw [rowMass_map]
    exact Rat.le_trans (A.actual_type_predecessor_mass ip take sample D word reach y t0 b0 scale sizes upper tip)
      (A.resident_child_budget_paid ip sample tr actual t0 T0 big ρtiny core tip bad good y)
  have real := Charge.paper_fixed_host fees E.block m x mono R T q big micro (exactMean F)
    (Rat.le_of_lt t0) guests preds occupied res (fun O shape => by
      change Mode.owners C.owners = Mode.owners O at shape
      injection shape with eq
      subst O
      exact ⟨C.labels.owned_capacity C.design,fun a => Nat.le_of_eq (C.labels.roster_count C.design a)⟩)
    (deg x)
  simpa only [fees,rowMass_map] using real

/-- The full fixed-host omission for the reached no-stop chronology
is paid by the actual reserved degree, owner roster, and child
charges. Its units are exactly those of the normalized forecaster. -/
theorem compiled_native_missed_bound
    (large : 462≤b) (mask : Fin b→Fin b→Bool) {X : Ledger F 3} {st : List (Fin b)}
    (sample : Trace (layout b large mask) (.owners C.owners)
      (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    {tiny : Bool} {dummy : Fin b} {policy : Policy (postLayout b large mask) (.owners C.owners) F 3}
    (D : Walk.Certified (P:=postLayout b large mask) (m:=.owners C.owners) (a:=dummy)
      (stop:=A.nativeStop ip tiny) (policy:=policy)
      (A.PolicyInvariant ip (postLayout b large mask) X tiny) (A.carriedLedger ip X) (A.postTasks ip))
    (word : List (Fin b)) (reach : D.run.Reached word)
    (safe : A.nativeStop ip tiny (D.walk.realized word)=false)
    (t0 : 0<exactMean F) (T0 : 0<T) (big : 1000000≤R) (ρtiny : ρ≤(1:Rat)/2000)
    (sizes : ∀ i,2≤(F i).size) (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (two : ∀ i,2≤(F i).coreCount) (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (x : Fin b) (micro : 1000*R^100*T≤cellSize b (label x)) :
    rowMass (D.walk.entered word) (A.nativeMissed x)≤(1:Rat)/(1000*(R:Rat)^40) := by
  let P := postLayout b large mask
  let m := Mode.owners C.owners
  let q := cellSize b (label x)
  let L := D.walk.entered word
  have real := A.compiled_native_fee_bound ip A.ordinaryFlag large mask sample D word reach safe
    t0 T0 big ρtiny sizes upper two core tip initialBad x micro
  have cq : poolMass (P:=P) x=(q:Rat) := by unfold poolMass; rw [post_pool_exact]; rfl
  have q0 : 0<(q:Rat) := Rat.natCast_pos.mpr (cell_pos b large _)
  have estimate := rowMass_le L (A.nativeMissed x) _
    (fun v vm => A.missed_charge_exactly_ordinary ip t0 v (D.walk.actual_task word reach v vm) x)
  have sf (v : Entered policy) (_ : v∈L) :
      (A.actualOrdinaryCharge v).missedFee m x/(poolMass (P:=P) x*exactMean F)=
      ((q:Rat)*exactMean F)⁻¹*((A.actualOrdinaryCharge v).missedFee m x) := by
    rw [cq,Rat.div_def,Rat.mul_comm]
  rw [rowMass_congr _ _ _ sf,rowMass_scale,←rowMass_map] at estimate
  rw [List.map_id'] at estimate
  apply Rat.le_trans estimate
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos q0 t0)
  rw [Rat.mul_comm (((q:Rat)*exactMean F)⁻¹),Rat.mul_assoc,
    Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.mul_pos q0 t0)),Rat.mul_one]
  have commute : (1:Rat)/(1000*(R:Rat)^40)*((q:Rat)*exactMean F)=
      (q:Rat)*exactMean F/(1000*(R:Rat)^40) := by simp [Rat.div_def,Rat.one_mul,Rat.mul_comm]
  rw [commute]
  exact real

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
