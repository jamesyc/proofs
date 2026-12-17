module
public import BHPT.PinInnerConcentration
public import BHPT.PinAssembledBank
public import BHPT.BinaryWitnessTests

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor Binary
variable {l r m : Nat}

/-- A realized weighted test specified before sampling the merge
coins. Every listed ID refers to one of the retained integer copies. -/
structure SelectedCopyTest (m : Nat) where
  copies : List (Fin m)
  distinct : copies.Nodup
  weight : Fin m→Rat
  bound : Rat
  bound0 : 0≤bound
  range : ∀ x,Box (weight x) bound

noncomputable def SelectedCopyTest.family {lines : Fin m→Line l r} {n : Nat}
    {scope : Fin m→Bool} (T : SelectedCopyTest m) (P : DyadicPlan lines n scope) (d : Nat) :
    List (RangedRead (PlanAddress m)) :=
  selectedCopyFamily P d T.weight T.bound T.bound0 T.range T.copies

def SelectedCopyTest.rowCredit (T : SelectedCopyTest m) (q n d : Nat) : Rat :=
  (copyConeBudget q n d:Rat)*T.bound

def SelectedCopyTest.totalCredit (T : SelectedCopyTest m) (q n d : Nat) : Rat :=
  ((T.copies.length*(copyConeBudget q n d*(2*2^n)):Nat):Rat)*T.bound

/-- The same realized merge matching passes all the weighted tests
in this protection fiber. Numeric envelope hypotheses concern only
copy counts and range lengths, not hypothetical concentration. -/
theorem choose_selected_copy_tests (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀,∀ {l r m n : Nat} {lines : Fin m→Line l r} {scope : Fin m→Bool}
      (P : DyadicPlan lines n scope) (q d : Nat) (s : Rat) (_s0 : 0≤s) (_s1 : s≤1)
      (_cap : ∀ p,degree ((List.finRange m).map lines) p≤q)
      (T : List (SelectedCopyTest m)) (_count : T.length≤Q^K)
      (_room : ∀ t∈T,t.rowCredit q n d≤1/(Q:Rat) ∧
        t.rowCredit q n d*t.totalCredit q n d≤1/(Q:Rat)),
      ∃ ω∈outcomes (planAddresses m n),∀ t∈T, Box
        (scoreOf (t.family P d) ω-expectation (planProb s) (planAddresses m n) (scoreOf (t.family P d))) δ := by
  obtain ⟨Q₁,choose⟩ := TerminalMoments.initial_terminal_sample K 1 δ (by decide) δ0
  refine ⟨Q₁,?_⟩
  intro Q hQ l r m n lines scope P q d s s0 s1 cap T count room
  let A := planAddresses m n
  let F := fun t : SelectedCopyTest m => t.family P d
  have laws : ∀ a∈A,0≤planProb s a∧planProb s a≤1 := fun a _ => tagged_law s s0 s1 a.2
  have bounds (x : SelectedCopyTest m) :
      (∀ a,addressWidth (F x) a≤x.rowCredit q n d) ∧ rangeTotal A (F x)≤x.totalCredit q n d :=
    selected_copy_family_credit P d q cap x.weight x.bound x.bound0 x.range x.copies x.distinct
  have vars (t : SelectedCopyTest m) (ht : t∈T) :
      (A.map (fun a => planProb s a*addressWidth (F t) a*addressWidth (F t) a)).sum≤1/(Q:Rat) := by
    have t0 : 0≤t.rowCredit q n d := Rat.mul_nonneg Rat.natCast_nonneg t.bound0
    have C := raw_read_squared_credit A (planProb s) (F t) (t.rowCredit q n d)
      (fun a ha => (laws a ha).2) (fun a _ => (bounds t).1 a)
    exact Rat.le_trans C (Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left (bounds t).2 t0) (room t ht).2)
  obtain ⟨ω,mem,hit⟩ := choose Q hQ A (planProb s) T (fun t => scoreOf (F t))
    (fun t => addressWidth (F t)) (plan_addresses_nodup m n) laws count
    (fun t ht a _ => ⟨read_score_spread (F t) a,Rat.le_trans ((bounds t).1 a) (room t ht).1⟩) vars
  exact ⟨ω,mem,fun t ht => ⟨Rat.le_of_lt (hit t ht).1,Rat.le_of_lt (hit t ht).2⟩⟩

noncomputable def PinBank.hubRow (B : PinBank l r) (n : Nat)
    (keep : Port l r→Bool) (T : Line l r→Bool) (c : Rat) (c0 : 0≤c) :
    SelectedCopyTest (B.prepared n keep).colored.length where
  copies := markCopies (fun x => (B.prepared n keep).colored[x.val].1) T
  distinct := (List.nodup_finRange _).filter _
  weight := fun _ => c
  bound := c
  bound0 := c0
  range := fun _ => ⟨by grind,Rat.le_refl⟩

noncomputable def PinBank.selectedHubCount (B : PinBank l r) (n d : Nat)
    (keep : Port l r→Bool) (T : Line l r→Bool)
    (ω : PlanAddress (B.prepared n keep).colored.length→Bool) : Nat :=
  count (markCopies (fun x => (B.prepared n keep).colored[x.val].1) T)
    (executePlan (B.prepared n keep).plan (readPlan ω) d).mask

theorem native_hub_count_score (B : PinBank l r) (n d : Nat) (keep : Port l r→Bool)
    (T : Line l r→Bool) (ω : PlanAddress (B.prepared n keep).colored.length→Bool)
    (c : Rat) (c0 : 0≤c) :
    scoreOf ((B.hubRow n keep T c c0).family (B.prepared n keep).plan d) ω=
      c*(B.selectedHubCount n d keep T ω:Rat) := by
  unfold SelectedCopyTest.family
  rw [selected_copy_score_value]
  simp only [PinBank.hubRow,rat_sum_map_scale]
  exact congrArg (fun x : Rat => c*x) (sum_indicators _ _)

/-- Mean of the integer number of selected copies on the entire
hub row, not the probability of at least one slot. No exclusivity
between different tips is assumed in this step. -/
theorem PinBank.hub_count_forecast (B : PinBank l r) (n d : Nat)
    (T : Line l r→Bool) (keep : Port l r→Bool) (s lo : Rat)
    (s0 : 0≤s) (s1 : s≤1) (l0 : 0≤lo) (low : lo≤((1:Rat)/2)*(s-2*s^(d+1))) :
    let μ := expectation (planProb s) (planAddresses (B.prepared n keep).colored.length n)
      (fun ω => (B.selectedHubCount n d keep T ω:Rat))
    ((2^n:Nat):Rat)*lo^n*B.forecast n T keep≤μ ∧ μ≤B.forecast n T keep := by
  let P := B.prepared n keep
  let L := markCopies (fun i : Fin P.colored.length => P.colored[i.val].1) T
  have eq : (fun ω => (B.selectedHubCount n d keep T ω:Rat))=
      fun ω => (L.map (fun x => underPlan P.plan d x ω)).sum :=
    funext (fun ω => (sum_indicators L (executePlan P.plan (readPlan ω) d).mask).symm)
  have eq' : B.forecast n T keep=(L.length:Rat)*((2^n:Nat):Rat)⁻¹ := by
    change roundedMean n B.lines (B.liveWeight keep) T=(L.length:Rat)*_
    rw [rounded_mean_formula,show L.length=_ from protected_plan_size P T]
  change _≤expectation _ _ (fun ω => (B.selectedHubCount n d keep T ω:Rat)) ∧
    expectation _ _ (fun ω => (B.selectedHubCount n d keep T ω:Rat))≤_
  rw [eq,expectation_sum]
  have A (x : Fin P.colored.length) (_ : x∈L) :
      lo^n≤expectation (planProb s) (planAddresses P.colored.length n) (fun ω => underPlan P.plan d x ω) ∧
       expectation (planProb s) (planAddresses P.colored.length n) (fun ω => underPlan P.plan d x ω)≤
          (((1:Rat)/2)*s)^n := by
    rw [show expectation (planProb s) (planAddresses P.colored.length n) (fun ω => underPlan P.plan d x ω)=
      pinPresence P.plan s d x from flat_plan_expectation P.plan s d (fun M => indicator (M.mask x))]
    simpa only [indicator,ite_true,Rat.mul_one] using
      dyadic_pin_probability P.plan s s0 s1 d lo l0 low x
  have U := rat_sum_map_le L _ _ (fun x hx => (A x hx).2)
  have D := rat_sum_map_le L _ _ (fun x hx => (A x hx).1)
  rw [rat_sum_const] at U D
  have ok : 0<((2^n:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have cancel := Rat.mul_inv_cancel _ (Rat.ne_of_gt ok)
  have inv : ((1:Rat)/2)^n=((2^n:Nat):Rat)⁻¹ := by
    have h := half_pow_times_count n
    have H := congrArg (fun r : Rat => r*((2^n:Nat):Rat)⁻¹) h
    grind
  rw [eq']
  constructor
  · refine Rat.le_trans ?_ D
    let k := ((2^n:Nat):Rat)
    let a := lo^n
    let b := (L.length:Rat)
    change k*a*(b*k⁻¹)≤b*a
    have e : k*a*(b*k⁻¹)=(k*k⁻¹)*(a*b) := by
      calc
        _ = k*(a*(b*k⁻¹)) := Rat.mul_assoc ..
        _ = k*((a*b)*k⁻¹) := congrArg (k*·) (Rat.mul_assoc ..).symm
        _ = k*(k⁻¹*(a*b)) := congrArg (k*·) (Rat.mul_comm ..)
        _ = _ := (Rat.mul_assoc ..).symm
    rw [e,show k*k⁻¹=1 from cancel,Rat.one_mul,Rat.mul_comm a b]
    exact Rat.le_refl
  · exact Rat.le_trans U (Rat.mul_le_mul_of_nonneg_left
      (inv ▸ dyadic_upper_ratio s n s0 s1) Rat.natCast_nonneg)

end BHPT.AtomPrep.PinMerge
