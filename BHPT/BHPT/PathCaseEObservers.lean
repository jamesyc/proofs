module
public import BHPT.PathCaseESampling
public import BHPT.OriginalStock

@[expose] public section

/-! A single exact E-side draw for all ordinary observer rows and the
two aggregate quota tests. Sparse rows may use 1/N units, while a global
quota test can use 1/N²; both share the same original path-address tape. -/

namespace BHPT.PathCase.EFlip
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments BHPT.SmallCore

private theorem flat_sum {α β : Type} (L : List α) (G : α → List β) (w : β→Rat) :
    ((L.flatMap G).map w).sum=(L.map fun x => ((G x).map w).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

abbrev Pattern := Bool × Bool × Fin 16
def patterns : List Pattern :=
  [false,true].flatMap fun u => [false,true].flatMap fun w =>
    (List.finRange 16).map fun t => (u,w,t)

@[simp] theorem pattern_count : patterns.length=64 := by decide
theorem patterns_nodup : patterns.Nodup := by decide
@[simp] theorem pattern_mem (x : Pattern) : x∈patterns := by
  obtain ⟨u,w,t⟩ := x
  cases u <;> cases w <;> simp [patterns]

theorem fourIndex_rec (t : Fin 16) :
    fourIndex (t.val.testBit 0) (t.val.testBit 1) (t.val.testBit 2) (t.val.testBit 3)=t := by
  have h : ∀ t : Fin 16,
      fourIndex (t.val.testBit 0) (t.val.testBit 1) (t.val.testBit 2) (t.val.testBit 3)=t := by decide
  exact h t

def drawn {j : Nat} (ω : SideBit j→Bool) (i : Fin j) : Pattern :=
  let u := ω (i,4)
  (u,ω (i,if u then 6 else 5),fourIndex (ω (i,0)) (ω (i,1)) (ω (i,2)) (ω (i,3)))

theorem takes_pattern {j : Nat} (i : Fin j) (x : Pattern) (ω : SideBit j→Bool) :
    takes (reads i x.1 x.2.1 x.2.2) ω=true ↔ x=drawn ω i := by
  constructor
  · intro h
    obtain ⟨u,w,t⟩ := x
    obtain ⟨a,b,c,d,e,f⟩ := (takes_reads i u w t ω).mp h
    apply Prod.ext e.symm
    apply Prod.ext
    · change w=ω (i,if ω (i,4) then 6 else 5)
      rw [e,f]
    · change t=fourIndex (ω (i,0)) (ω (i,1)) (ω (i,2)) (ω (i,3))
      rw [a,b,c,d,fourIndex_rec]
  · rintro rfl
    obtain ⟨a,b,c,d⟩ := fourIndex_bits (ω (i,0)) (ω (i,1)) (ω (i,2)) (ω (i,3))
    exact (takes_reads _ _ _ _ _).mpr ⟨a.symm,b.symm,c.symm,d.symm,rfl,rfl⟩

theorem takes_pattern_false {j : Nat} (i : Fin j) (x : Pattern) (ω : SideBit j→Bool)
    (h : x≠drawn ω i) : takes (reads i x.1 x.2.1 x.2.2) ω=false := by
  cases q : takes (reads i x.1 x.2.1 x.2.2) ω
  · rfl
  · exact False.elim (h ((takes_pattern i x ω).mp q))

structure Observer (j : Nat) where
  jobs : List (Fin j)
  distinct : jobs.Nodup
  value : Fin j→SevenWord→Rat
  nonnegative : ∀ i w,0≤value i w
  scale : Rat
  scale0 : 0≤scale

namespace Observer
variable {j : Nat} (R : Observer j) (start finish : Fin j→Bool)

def pointTerm (i : Fin j) (x : Pattern) : TestTerm (SideBit j) :=
  ⟨reads i x.1 x.2.1 x.2.2,
   R.scale*R.value i (ofBits (start i) (finish i) x.1 x.2.1 x.2.2),
   Rat.mul_nonneg R.scale0 (R.nonnegative _ _)⟩

def probes : List (TestTerm (SideBit j)) :=
  R.jobs.flatMap fun i => patterns.map (R.pointTerm start finish i)

def actual (ω : SideBit j→Bool) : Rat :=
  R.scale*(R.jobs.map fun i => R.value i (realizeWord (start i) (finish i) ω i)).sum

def predicted (C : CenterLaw) : Rat :=
  R.scale*(R.jobs.map fun i => (patterns.map fun x =>
    (C.pair x.1 x.2.1/16)*R.value i (ofBits (start i) (finish i) x.1 x.2.1 x.2.2)).sum).sum

theorem point_score (i : Fin j) (ω : SideBit j→Bool) :
    score (patterns.map (R.pointTerm start finish i)) ω =
      R.scale*R.value i (realizeWord (start i) (finish i) ω i) := by
  unfold score
  rw [List.map_map]
  let x := drawn ω i
  have d : (patterns.filter fun p => p==x).Perm [x] :=
    (List.perm_ext_iff_of_nodup (patterns_nodup.filter _) (by simp)).mpr (by
      intro a; simp)
  have len := rat_sum_perm d (fun p => (R.pointTerm start finish i p).weight)
  rw [List.map_singleton,List.sum_singleton] at len
  have eq (y : Pattern) : (R.pointTerm start finish i y).score ω =
      if y==x then (R.pointTerm start finish i y).weight else 0 := by
    by_cases h : y=x
    · subst y
      have a := (takes_pattern i x ω).mpr rfl
      simp [TestTerm.score,pointTerm,indicator,a]
    · have a := takes_pattern_false i y ω h
      simp [TestTerm.score,pointTerm,indicator,a,h]
  simp only [Function.comp_def,eq,←sum_filter_as_ite]
  rw [len]
  exact congrArg (fun w => R.scale*R.value i w)
    ((exact_word i (start i) (finish i) x.1 x.2.1 x.2.2 ω
      ((takes_pattern i x ω).mpr rfl)).symm)

theorem score_exact (ω : SideBit j→Bool) : score (R.probes start finish) ω=R.actual start finish ω := by
  unfold score probes actual
  rw [flat_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact R.point_score start finish i ω

theorem point_mean (C : CenterLaw) (i : Fin j) (x : Pattern) :
    expectation (fun a : SideBit j => C.bit a.2) (DPair.addresses j 7) ((R.pointTerm start finish i x).score) =
        R.scale*((C.pair x.1 x.2.1/16)*R.value i (ofBits (start i) (finish i) x.1 x.2.1 x.2.2)) := by
  change expectation _ _ (fun ω => (R.scale*R.value i _)*indicator
    (takes (reads i x.1 x.2.1 x.2.2) ω))=_
  rw [exp_scale,word_mean C i x.1 x.2.1 x.2.2]
  grind

theorem mean_exact (C : CenterLaw) :
    expectation (fun a : SideBit j => C.bit a.2) (DPair.addresses j 7)
     (score (R.probes start finish))=R.predicted start finish C := by
  unfold score probes predicted
  have q : (fun ω : SideBit j→Bool =>
      ((R.jobs.flatMap fun i => patterns.map (R.pointTerm start finish i)).map fun t => t.score ω).sum) =
    (fun ω => (R.jobs.map fun i => (patterns.map fun x => (R.pointTerm start finish i x).score ω).sum).sum) := by
    funext ω
    rw [flat_sum]
    simp only [List.map_map,Function.comp_def]
  rw [q,expectation_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [expectation_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  exact List.map_congr_left (fun x _ => R.point_mean start finish C i x)

theorem probe_rank {a : TestTerm (SideBit j)} (h : a∈R.probes start finish) :
    a.bits.length≤6 := by
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  change 6≤6
  decide

theorem probe_length : (R.probes start finish).length=64*R.jobs.length := by
  simp [probes,List.length_flatMap,DegreeLedger.sum_map_const]

theorem touches_mass (a : SideBit j) :
    ((R.probes start finish).filter fun t => t.inspects a).length≤64 := by
  unfold probes
  let res (i : Fin j) := (patterns.map (R.pointTerm start finish i)).filter (·.inspects a)
  have no (i : Fin j) (h : i≠a.1) : res i=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mx
    have q := (List.mem_filter.mp mx).2
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mx).1
    have r := TestTerm.inspects_iff.mp q
    have z : (R.pointTerm start finish i w).bits.map Prod.fst =
      [(i,0),(i,1),(i,2),(i,3),(i,4),(i,if w.1 then 6 else 5)] := rfl
    rw [z] at r
    exact h (by simp only [List.mem_cons,List.not_mem_nil,or_false] at r
                rcases r with r|r|r|r|r|r <;> exact (congrArg Prod.fst r).symm)
  have eq : ((R.jobs.flatMap fun i => patterns.map (R.pointTerm start finish i)).filter
      (·.inspects a))=R.jobs.flatMap res := List.filter_flatMap
  rw [eq,List.length_flatMap]
  have near := DegreeLedger.sum_map_le R.jobs (fun i => (res i).length)
    (fun i => if i=a.1 then 64 else 0) (fun i _ => by
      by_cases h : i=a.1
      · subst i
        simpa only [ite_true,List.length_map,pattern_count] using
          (List.length_filter_le (·.inspects a) (patterns.map (R.pointTerm start finish a.1)))
      · simp [h,no i h])
  have cap' : ((R.jobs.map fun i => if i=a.1 then 64 else 0).sum)≤64 := by
    have s := DegreeLedger.sum_filter_as_weight R.jobs (fun i => i==a.1) (fun _ => 64)
    have eq : ((R.jobs.filter (fun i => i==a.1)).map (fun _ => 64)).sum =
        (R.jobs.map (fun i => if i=a.1 then 64 else 0)).sum := by simpa only [beq_iff_eq] using s
    rw [←eq]
    have d : (R.jobs.filter fun i => i==a.1).Nodup := R.distinct.filter _
    have k := d.length_le_of_subset (l₂:=[a.1]) (fun x h =>
      List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp h).2))
    simpa only [DegreeLedger.sum_map_const,List.length_singleton] using Nat.mul_le_mul_left 64 k
  exact Nat.le_trans near cap'


/-- All row-normalized and whole-Diagonal-normalized tests use this
same tape and actual enumeration. Cutoff is the closed raw bound. -/
theorem sample {j : Nat} (C : CenterLaw) (start finish : Fin j→Bool)
    (N K : Nat) (B ε : Rat) (B0 : 0≤B) (e0 : 0<ε)
    (T : List (Observer j)) (big : rawCutoff K ε (WeightedSplit.exposure (64*B) (64*B) 6)≤N)
    (many : T.length≤N^K)
    (point : ∀ R∈T,∀ i w,R.value i w≤B)
    (small : ∀ R∈T,R.scale≤(N:Rat)⁻¹)
    (mass : ∀ R∈T,R.scale*(R.jobs.length:Rat)≤1) :
    ∃ ω∈outcomes (DPair.addresses j 7),∀ R∈T,
      -ε<R.actual start finish ω-R.predicted start finish C ∧
      R.actual start finish ω-R.predicted start finish C<ε := by
  have B1 : 0≤64*B := Rat.mul_nonneg (by decide) B0
  have weight (R : Observer j) (h : R∈T) (a : TestTerm (SideBit j))
      (m : a∈R.probes start finish) : a.weight≤B*R.scale := by
    obtain ⟨i,_,k⟩ := List.mem_flatMap.mp m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp k
    change R.scale*R.value i (ofBits (start i) (finish i) x.1 x.2.1 x.2.2)≤B*R.scale
    rw [Rat.mul_comm B]
    exact Rat.mul_le_mul_of_nonneg_left (point R h _ _) R.scale0
  have tn (R : Observer j) (h : R∈T) :
      ((R.probes start finish).map TestTerm.weight).sum≤64*B := by
    have z := rat_sum_map_le _ TestTerm.weight (fun _ => B*R.scale) (weight R h)
    rw [rat_sum_const,R.probe_length,Rat.natCast_mul] at z
    have h := Rat.mul_le_mul_of_nonneg_left (mass R h) B1
    refine Rat.le_trans z ?_
    have eq : ((64:Nat):Rat)*(R.jobs.length:Rat)*(B*R.scale)=(64*B)*(R.scale*(R.jobs.length:Rat)) := by grind
    rw [eq]
    simpa only [Rat.mul_one] using h
  have pr (R : Observer j) (h : R∈T) (a : SideBit j) :
      sensitivity (R.probes start finish) a≤(64*B)/(N:Rat) := by
    refine Rat.le_trans (sensitivity_cardinal _ _ (Rat.mul_nonneg B0 R.scale0)
      (weight R h) (R.touches_mass start finish a)) ?_
    simp only [Rat.div_def,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (small R h) B0) (by decide)
  obtain ⟨ω,hw,r⟩ := WeightedSplit.choose N K 6 (64*B) (64*B) ε B1 B1 e0 big
    (DPair.addresses j 7) (fun a => C.bit a.2) T (fun R => R.probes start finish)
    DPair.addresses_nodup (fun a _ => C.bit_legal a.2) many
    (fun R _ _ h => R.probe_rank start finish h) tn (fun R h a _ => pr R h a)
  exact ⟨ω,hw,fun R h => by simpa only [R.score_exact,R.mean_exact] using r R h⟩

end Observer
end BHPT.PathCase.EFlip
