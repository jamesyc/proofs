module
public import BHPT.SmallCoreDiffuseTotalGuard

@[expose] public section

/-! The original prefixes themselves compile the chronological sample
plan, including bad slots at their real positions. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule
open SafePairs BlockEligibility Chronology SiteInventory PaperPressure
open PrefixBills
variable {F : Family b} {t ρ : Rat} (C : Prepared F t ρ)
variable {p T R : Nat}

structure Plan {F : Family b} {t ρ : Rat} (C : Prepared F t ρ) (p T R : Nat) where
  root : (i : Fin b) → Fin (F i).order
  pool : (i : Fin b) → Fin (F i).order → Fin p
  sites : (i : Fin b) → List (Fin (F i).order)
  genuine : ∀ i,(sites i).IsPrefix (order (F i) (root i) (C.initial.live i))
  sampleMass : ∀ i,rowMass ((sites i).filter
    (good (F i) (root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4)))
    (fun u => (tipCount (F i) u:Rat)) ≤ ((2:Rat)/10000000000)*t

/-- Construct the plan from the actual per-original-guest shortest
qualifying prefixes and the paper's mean/tiny-pile scale. The pool
assignment can be specified later without changing those chosen sites. -/
theorem build_plan {F : Family b} {t ρ : Rat} (C : Prepared F t ρ) (p T R : Nat)
    (root : (i : Fin b)→Fin (F i).order)
    (pool : (i : Fin b)→Fin (F i).order→Fin p)
    (T0 : 0<T) (Tsmall : (T:Rat)≤t/4) (t0 : 0<t) (big : 1000000≤R)
    (ρ0 : 0≤ρ) (ρfew : ρ≤(1:Rat)/20000000000)
    (size : ∀ i,2≤(F i).size)
    (near : ∀ i,(99:Rat)/100*t≤((F i).size:Rat) ∧ ((F i).size:Rat)≤(101:Rat)/100*t)
    (few : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t) :
    Nonempty (Plan C p T R) := by
  let alpha : Rat := (1:Rat)/10000000000
  let w (i : Fin b) (u : Fin (F i).order) : Rat := (tipCount (F i) u:Rat)
  let flag (i : Fin b) := good (F i) (root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4)
  have ρtiny : ρ≤(1:Rat)/400000 := Rat.le_trans ρfew (by decide +kernel)
  have rN : 100≤R^4 := Nat.le_trans (by decide +kernel : 100≤1000000^4)
    (Nat.pow_le_pow_left big 4)
  have rR := Rat.natCast_le_natCast.mpr rN
  push_cast at rR
  have αp : 0<alpha := by decide +kernel
  have each (i : Fin b) : ∃ U : List (Fin (F i).order),
      U.IsPrefix (order (F i) (root i) (C.initial.live i)) ∧
      rowMass (U.filter (flag i)) (w i)≤((2:Rat)/10000000000)*t := by
    obtain ⟨x,xm⟩ := core_root (F i) (size i)
    have h := (F i).core_edge_count xm
    have e := few i
    have edge : ((F i).coreGraph.edges.length:Rat)≤(T:Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    have q := C.unplaced_good i (root i) (T:Rat) ((R:Rat)^4) (Rat.natCast_pos.mpr T0)
      t0 rR ρ0 ρtiny (size i) (near i) edge Tsmall (tip i)
    have tar := Rat.mul_le_mul_of_nonneg_right (show alpha≤(28:Rat)/100 by decide +kernel)
      (Rat.le_of_lt t0)
    obtain ⟨U,V,eq,_,hi,_⟩ := sample_prefix (F i) (root i) (C.initial.live i) (t/(T:Rat))
      ((R:Rat)^4) (alpha*t) (2*ρ*t) (Rat.mul_pos αp t0)
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) ρ0) (Rat.le_of_lt t0))
      (Rat.le_trans tar q) (fun u um => tip i u ((order_iff _ _ _ _).mp um).1)
    refine ⟨U,⟨V,eq.symm⟩,?_⟩
    have cost := Rat.mul_le_mul_of_nonneg_right ρfew (Rat.le_of_lt t0)
    change rowMass (U.filter (flag i)) (w i)<alpha*t+2*ρ*t at hi
    unfold alpha at hi
    grind
  let sites := fun i => Classical.choose (each i)
  exact ⟨⟨root,pool,sites,fun i => (Classical.choose_spec (each i)).1,
    fun i => (Classical.choose_spec (each i)).2⟩⟩

namespace Plan
variable {C} (A : Plan C p T R)

noncomputable def goodList (i : Fin b) : List (Fin (F i).order) :=
  (A.sites i).filter (good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4))

theorem prefix_core (i : Fin b) (u : Fin (F i).order) (hm : u∈A.sites i) :
    u∈(F i).coreLabels ∧ u∉C.initial.live i :=
  (order_iff _ _ _ _).mp ((A.genuine i).mem hm)

theorem prefix_nd (i : Fin b) : (A.sites i).Nodup :=
  (A.genuine i).sublist.nodup (order_distinct _ _ _)

noncomputable def read (i : Fin b) (u : Fin (F i).order) : SampleFactorial.Site b p :=
  let pass := good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u
  let x : Rat := if pass then min 1 (max 0 ((tipCount (F i) u:Rat)/t)) else 0
  ⟨i,A.pool i u,x,by
    unfold x
    split
    · rw [Rat.min_def,Rat.max_def]
      split <;> split <;> grind
    · exact Rat.le_refl,by
    unfold x
    split
    · rw [Rat.min_def]
      split <;> grind
    · decide⟩

noncomputable def task (i : Fin b) (u : Fin (F i).order) : Task F p 3 :=
  sampleTask t T R (A.read i u) (A.root i) u (C.initial.live i)

noncomputable def tasks : List (Task F p 3) :=
  (List.finRange b).flatMap (fun i => (A.sites i).map (A.task i))

theorem task_iff (s : Task F p 3) :
    s∈A.tasks ↔ ∃ i,∃ u∈A.sites i,s=A.task i u := by
  unfold tasks
  constructor
  · intro h
    obtain ⟨i,_,there⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp there
    exact ⟨i,u,hu,eq.symm⟩
  · rintro ⟨i,u,hu,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨u,hu,rfl⟩⟩

theorem task_sample_charge (s : Task F p 3) (hm : s∈A.tasks)
    (positive : 0<s.increment 1) :
    s.original∈A.goodList s.read.guest ∧ s.increment 1≤tipCount (F s.read.guest) s.original := by
  obtain ⟨i,u,hu,rfl⟩ := (A.task_iff s).mp hm
  let pass := good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u
  have on : pass=true := by
    by_cases yes : pass=true
    · exact yes
    · have off : pass=false := Bool.eq_false_iff.mpr yes
      change good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=false at off
      simp [task,sampleTask,read,off,show (1:Fin 3)≠0 by decide] at positive
  change good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=true at on
  constructor
  · exact List.mem_filter.mpr ⟨hu,on⟩
  · simp [task,sampleTask,read,on,show (1:Fin 3)≠0 by decide]

theorem task_bad_charge (s : Task F p 3) (hm : s∈A.tasks) :
    s.original∈(F s.read.guest).coreLabels ∧
      s.increment 2≤(F s.read.guest).coreGraph.degree s.original := by
  obtain ⟨i,u,hu,rfl⟩ := (A.task_iff s).mp hm
  refine ⟨(A.prefix_core _ _ hu).1,?_⟩
  simp [task,sampleTask,read,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  by_cases yes : good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=true <;> simp [yes]

theorem read_exact (t0 : 0<t) (ρtiny : ρ≤(1:Rat)/2)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*t)
    (s : Task F p 3) (hm : s∈A.tasks) : s.read.weight=(s.increment 1:Rat)/t := by
  obtain ⟨i,u,hu,rfl⟩ := (A.task_iff s).mp hm
  have cap := tip i u (A.prefix_core _ _ hu).1
  let w : Rat := (tipCount (F i) u:Rat)
  have w0 : 0≤w := Rat.natCast_nonneg
  have room : w≤t := by
    have h := Rat.mul_le_mul_of_nonneg_right ρtiny (Rat.le_of_lt t0)
    change w≤_ at cap
    grind
  have inv0 : 0≤t⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr t0)
  have nz : t≠0 := Rat.ne_of_gt t0
  have h0 : 0≤w/t := Rat.mul_nonneg w0 inv0
  have h1 : w/t≤1 := by
    apply Rat.le_of_mul_le_mul_right _ t0
    rw [Rat.div_mul_cancel nz,Rat.one_mul]
    exact room
  have clean : min (1:Rat) (max 0 (w/t))=w/t := by
    rw [Rat.max_def,Rat.min_def]
    split <;> split <;> grind
  let yes := good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u
  have eq : yes=true ∨ yes=false := Bool.eq_false_or_eq_true yes
  rcases eq with on | off
  · change good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=true at on
    simpa only [task,sampleTask,read,on,show (1:Fin 3)≠0 by decide,ite_false,ite_true] using clean
  · change good (F i) (A.root i) (C.initial.live i) (t/(T:Rat)) ((R:Rat)^4) u=false at off
    simp [task,sampleTask,read,off,show (1:Fin 3)≠0 by decide]
    exact (Rat.zero_mul t⁻¹).symm

private theorem task_ids : (A.tasks.map PrefixBills.id).Nodup := by
  unfold tasks
  rw [List.map_flatMap]
  change List.Pairwise (fun a b => a≠b) _
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    rw [List.map_map]
    apply List.Pairwise.map _ _ (A.prefix_nd i)
    intro u v ne eq
    change (⟨i,u⟩ : OriginalId F)=⟨i,v⟩ at eq
    exact ne (eq_of_heq (Sigma.mk.inj eq).2)
  · apply (List.nodup_finRange b).imp
    intro i j ne x hx y hy eq
    rw [List.map_map] at hx hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst eq)

private def earlier (s k : Task F p 3) : Prop :=
  ∀ eq : s.read.guest=k.read.guest,
    (F k.read.guest).graph.depth (A.root k.read.guest) (eq ▸ s.original)≤
      (F k.read.guest).graph.depth (A.root k.read.guest) k.original

private theorem chron : A.tasks.Pairwise A.earlier := by
  unfold tasks
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    apply List.Pairwise.map (A.task i) (R := fun u v => (F i).graph.depth (A.root i) u≤(F i).graph.depth (A.root i) v)
      (S := A.earlier) _ ((order_parent_first _ _ _).sublist (A.genuine i).sublist)
    intro u v depth eq
    have h : eq=rfl := Subsingleton.elim _ _
    cases h
    exact depth
  · apply (List.nodup_finRange b).imp
    intro i j ne x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact False.elim (ne eq)

theorem scheduled_next_mask {Q : SampleFactorial.PoolLayout b p}
    {W K : List (Task F p 3)} {E : Ledger F 3} {xs : List (Fin b)}
    (i : Fin b) (u : Fin (F i).order)
    (atTask : A.tasks=W++A.task i u::K)
    (run : Trace Q (.owners C.owners) (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) W xs E)
    (t0 : 0<t) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ j,(F j).coreCount≤T)
    (tip : ∀ j v,v∈(F j).coreLabels→(tipCount (F j) v:Rat)≤2*ρ*t)
    (sized : b≤22*Q.poolSize (A.pool i u))
    (micro : 1000*R^100*T≤Q.poolSize (A.pool i u))
    (denom : Q.minDenom (A.pool i u)=sampleDenom ((1:Rat)/1000) (Q.poolSize (A.pool i u)))
    (mask : (199:Rat)/200*((1:Rat)/1000)*(Q.poolSize (A.pool i u):Rat)≤
        (((A.task i u).base Q).length:Rat)) :
    ready Q (.owners C.owners) E (A.task i u) := by
  have inA (s : Task F p 3) (hm : s∈W) : s∈A.tasks :=
    atTask ▸ List.mem_append_left _ hm
  have current : A.task i u∈A.tasks := atTask ▸ List.mem_append_right _ List.mem_cons_self
  have orig : u∈A.sites i := by
    obtain ⟨j,v,vm,eq⟩ := (A.task_iff _).mp current
    have ids : (⟨i,u⟩ : OriginalId F)=⟨j,v⟩ := congrArg PrefixBills.id eq
    have jEq := Sigma.mk.inj ids
    obtain rfl := jEq.1
    have vEq := eq_of_heq jEq.2
    exact vEq.symm ▸ vm
  have fresh : u∉E.block.live i := by
    intro used
    obtain ⟨late,hm,eq,paid⟩ := run.new_original_has_task i u used
      (A.prefix_core _ _ orig).2
    have same : PrefixBills.id late=PrefixBills.id (A.task i u) := by
      cases eq
      exact congrArg (Sigma.mk late.read.guest) paid
    have nd := A.task_ids
    rw [atTask,List.map_append,List.map_cons] at nd
    exact (List.nodup_append.mp nd).2.2 _ (List.mem_map.mpr ⟨late,hm,rfl⟩)
      _ List.mem_cons_self same
  have depth (s : Task F p 3) (hm : s∈W) : A.earlier s (A.task i u) := by
    have h := A.chron
    rw [atTask,List.pairwise_append] at h
    exact h.2.2 s hm _ List.mem_cons_self
  have src (s : Task F p 3) (sm : s∈W) : ∃ (read : SampleFactorial.Site b p)
      (root u : Fin (F read.guest).order),u∈(F read.guest).coreLabels ∧
        s=sampleTask t T R read root u (C.initial.live read.guest) := by
    obtain ⟨j,v,vm,rfl⟩ := (A.task_iff _).mp (inA s sm)
    exact ⟨A.read j v,A.root j,v,(A.prefix_core _ _ vm).1,rfl⟩
  have bad := PrefixBills.native_bad_bill run T coreCap (fun s hm => A.task_bad_charge s (inA s hm))
  have sam := PrefixBills.native_sample_bill run t A.goodList
    (fun i => (A.prefix_nd i).filter _) (fun s hm => A.task_sample_charge s (inA s hm)) A.sampleMass
  exact next_sample_ready C run t0 big T0 ρtiny coreCap tip src sam bad (A.read i u)
    (A.root i) u depth fresh sized micro denom mask

private theorem trace_append {Q : SampleFactorial.PoolLayout b p} {M : Mode b}
    {Start Mid End : Ledger F 3} {L K : List (Task F p 3)} {xs ys : List (Fin b)}
    (a : Trace Q M Start L xs Mid) (b : Trace Q M Mid K ys End) :
    Trace Q M Start (L++K) (xs++ys) End := by
  induction a with
  | done => exact b
  | step S task rest ro selected x finish tail ih =>
    exact .step S task (rest++K) ro selected (x++ys) End (ih b)

/-- Realize the entire scheduled sample prefix on any fixed mask
satisfying the literal lower count. This does not select that mask or
assert expansion; the transition tree exposes all actual options. -/
theorem realize_on_mask (Q : SampleFactorial.PoolLayout b p)
    (t0 : 0<t) (big : 1000000≤R) (T0 : 0<T) (ρtiny : ρ≤(1:Rat)/2000)
    (coreCap : ∀ j,(F j).coreCount≤T)
    (tip : ∀ j v,v∈(F j).coreLabels→(tipCount (F j) v:Rat)≤2*ρ*t)
    (sized : ∀ j,b≤22*Q.poolSize j)
    (micro : ∀ j,1000*R^100*T≤Q.poolSize j)
    (denom : ∀ j,Q.minDenom j=sampleDenom ((1:Rat)/1000) (Q.poolSize j))
    (mask : ∀ s∈A.tasks,(199:Rat)/200*((1:Rat)/1000)*(Q.poolSize s.read.pool:Rat)≤
        ((s.base Q).length:Rat)) :
    let start : Ledger F 3 := ⟨C.initial,fun _ _ => 0⟩
    ∃ run : ForestRun b A.tasks.length,
      SampleFactorial.actualLayout Q run (A.tasks.map Task.read) ∧
        ∀ xs,run.Reached xs→∃ E,Trace Q (.owners C.owners) start A.tasks xs E := by
  let start : Ledger F 3 := ⟨C.initial,fun _ _ => 0⟩
  let M : Mode b := .owners C.owners
  let I (S : Ledger F 3) (K : List (Task F p 3)) : Prop :=
    ∃ pref hist,A.tasks=pref++K ∧ Trace Q M start pref hist S
  have avail (S : Ledger F 3) (s : Task F p 3) (K : List (Task F p 3)) (h : I S (s::K)) :
      ready Q M S s := by
    obtain ⟨pref,hist,eq,tr⟩ := h
    have here : s∈A.tasks := eq ▸ List.mem_append_right pref List.mem_cons_self
    obtain ⟨i,u,_,rfl⟩ := (A.task_iff s).mp here
    exact A.scheduled_next_mask i u eq tr t0 big T0 ρtiny coreCap tip
      (sized _) (micro _) (denom _) (mask _ here)
  have stay (S : Ledger F 3) (s : Task F p 3) (K : List (Task F p 3))
      (ok : ready Q M S s) (x : {x // x∈options Q M S s}) (h : I S (s::K)) :
      I (next Q M S s ok x) K := by
    obtain ⟨pref,hist,eq,tr⟩ := h
    let T' := next Q M S s ok x
    refine ⟨pref++[s],hist++[x.val],?_,?_⟩
    · simpa only [List.append_assoc,List.singleton_append] using eq
    · exact trace_append tr (.step S s [] ok x [] T' (.done _))
  obtain ⟨run,h,reached⟩ := actual_tree Q M I avail stay start A.tasks ⟨[],[],rfl,.done _⟩
  refine ⟨run,h,?_⟩
  intro xs ok
  obtain ⟨E,tr,_⟩ := reached xs ok
  exact ⟨E,tr⟩

end Plan
end BHPT.SmallCore.DiffuseOwner.SampleSchedule
