module
public import BHPT.PathCaseDPairTrim
public import BHPT.PathCaseRawCounts

@[expose] public section

/-! D− uses only finite independent indexed bits and an actual
column-capped exact trim. Every forecast is the explicit product of
the literal row--index Bernoulli probabilities, including complements. -/

namespace BHPT.PathCase.DPair
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments

variable {g n : Nat}

def rowLaw (eligible : Fin g → List (Fin n)) (mass : Fin g→Rat) (a : Address g n) : Rat :=
  mass a.1 / ((eligible a.1).length:Rat)

def terms (N : Nat) (eligible : Fin g → List (Fin n)) (i : Fin g) :
    List (TestTerm (Address g n)) :=
  (eligible i).map fun x => ⟨[((i,x),true)],(N:Rat)⁻¹,by
    by_cases h : N=0
    · subst N
      change (0:Rat)≤(0:Rat)⁻¹
      rw [Rat.inv_zero]
      exact Rat.le_refl
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h)))⟩

def forecast (p : Address g n→Rat) (T : List (TestTerm (Address g n))) : Rat :=
  (T.map fun t => t.weight *
    (t.bits.map fun u => prescribedWeight (p u.1) (some u.2)).prod).sum

theorem forecast_exact (p : Address g n→Rat) (T : List (TestTerm (Address g n)))
    (nd : ∀ t∈T,(t.bits.map Prod.fst).Nodup) :
    expectation p (addresses g n) (score T) = forecast p T := by
  have e : score T = fun ω => (T.map fun t => t.score ω).sum := rfl
  rw [e,expectation_sum]
  unfold forecast
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change expectation p (addresses g n)
    (fun ω => t.weight * indicator (takes t.bits ω)) = _
  rw [exp_scale,joint_event p (addresses g n) t.bits addresses_nodup (nd t ht)
    (fun a _ => mem_addresses a)]

theorem row_score (N : Nat) (E : Fin g → List (Fin n)) (i : Fin g)
    (ω : Address g n→Bool) :
    score (terms N E i) ω = ((sample E ω i).length:Rat)*(N:Rat)⁻¹ := by
  unfold score terms sample
  simp only [List.map_map,Function.comp_def,TestTerm.score]
  change ((E i).map fun x => (N:Rat)⁻¹*indicator (takes [((i,x),true)] ω)).sum = _
  rw [rat_sum_map_scale]
  have eq (x : Fin n) : takes [((i,x),true)] ω = ω (i,x) := by
    cases h : ω (i,x) <;> simp [takes,validBit,h]
  simp only [eq]
  have e : ((E i).map fun x => indicator (ω (i,x))).sum =
      (((E i).filter fun x => ω (i,x)).length:Rat) := by
    unfold indicator
    rw [←sum_filter_as_ite,rat_sum_const,Rat.mul_one]
  rw [e,Rat.mul_comm]

theorem row_forecast (N : Nat) (E : Fin g → List (Fin n)) (mass : Fin g → Rat)
    (i : Fin g) (pos : (E i).length>0) :
    forecast (rowLaw E mass) (terms N E i) = mass i * (N:Rat)⁻¹ := by
  unfold forecast terms
  simp only [List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Rat.mul_one,prescribedWeight,rowLaw]
  rw [rat_sum_const]
  have e : ((E i).length:Rat)≠0 :=
    Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
  simp only [Rat.div_def]
  calc
    _ = (((E i).length:Rat)*((E i).length:Rat)⁻¹)*(mass i*(N:Rat)⁻¹) := by grind
    _ = _ := by rw [Rat.mul_inv_cancel _ e,Rat.one_mul]

/-- Bernoulli sample on actual eligible addresses, with polynomially
many explicit row/column probes. On the same tape all actual rows are
trimmed to the exact quotas. -/
theorem choose_and_trim {ι : Type}
    (E : Fin g → List (Fin n)) (N K rank bound q surplus colCap : Nat)
    (mass : Fin g → Rat) (eps : Rat) (eps0 : 0<eps)
    (T : List ι) (cells : ι → List (TestTerm (Address g n)))
    (large : rawCutoff K eps (1+(rank:Rat)*bound)≤N)
    (many : g+T.length≤N^K) (r1 : 1≤rank) (b1 : 1≤bound)
    (nd : ∀ i,(E i).Nodup) (eligibleSize : ∀ i,0<(E i).length ∧ (E i).length≤N)
    (law : ∀ a,0≤rowLaw E mass a ∧ rowLaw E mass a≤1)
    (minMass : ∀ i,(q:Rat)*(N:Rat)⁻¹+eps≤mass i*(N:Rat)⁻¹)
    (maxMass : ∀ i,mass i*(N:Rat)⁻¹+eps≤((q+surplus:Nat):Rat)*(N:Rat)⁻¹)
    (money : g*surplus<(q+1)*colCap)
    (lengths : ∀ t∈T,(cells t).length≤bound*N)
    (ranks : ∀ t∈T,∀ a∈cells t,a.weight≤(1:Rat)/(N:Rat) ∧ a.bits.length≤rank)
    (sep : ∀ t∈T,∀ a,((cells t).filter fun w => w.inspects a).length≤1)
    (distinct : ∀ t∈T,∀ a∈cells t,(a.bits.map Prod.fst).Nodup) :
    ∃ ω∈outcomes (addresses g n),
      Nonempty (Trim (sample E ω) q surplus colCap) ∧
      ∀ t∈T, -eps<score (cells t) ω-forecast (rowLaw E mass) (cells t) ∧
        score (cells t) ω-forecast (rowLaw E mass) (cells t)<eps := by
  let tests : List (Sum (Fin g) ι) :=
    ((List.finRange g).map Sum.inl)++T.map Sum.inr
  let slab : Sum (Fin g) ι → List (TestTerm (Address g n)) :=
    Sum.elim (terms N E) cells
  have amt : tests.length≤N^K := by simpa [tests] using many
  have leq {t : Sum (Fin g) ι} (ht : t∈tests) :
      (slab t).length≤bound*N := by
    cases t with
    | inl i =>
      change ((E i).map _).length≤bound*N
      rw [List.length_map]
      exact Nat.le_trans (eligibleSize i).2 (by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right N b1)
    | inr t => exact lengths t (by simpa [tests] using ht)
  have rk {t : Sum (Fin g) ι} (ht : t∈tests) :
      ∀ a∈slab t,a.weight≤(1:Rat)/(N:Rat) ∧ a.bits.length≤rank := by
    cases t with
    | inl i =>
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨by simp [Rat.div_def],r1⟩
    | inr t => exact ranks t (by simpa [tests] using ht)
  have sp {t : Sum (Fin g) ι} (ht : t∈tests) :
      ∀ a,((slab t).filter fun w => w.inspects a).length≤1 := by
    cases t with
    | inl i =>
      intro a
      change (((E i).map _).filter _).length≤1
      rw [List.filter_map,List.length_map]
      refine singleton_count_by_unique _ (nd i) _ ?_
      intro x y hx hy ax ay
      have ax' : a=(i,x) := by
        simpa [Function.comp_def,TestTerm.inspects_iff] using ax
      have ay' : a=(i,y) := by
        simpa [Function.comp_def,TestTerm.inspects_iff] using ay
      exact congrArg Prod.snd (ax'.symm.trans ay')
    | inr t => exact sep t (by simpa [tests] using ht)
  have nn {t : Sum (Fin g) ι} (ht : t∈tests) : ∀ a∈slab t,(a.bits.map Prod.fst).Nodup := by
    cases t with
    | inl i =>
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      simp
    | inr t => exact distinct t (by simpa [tests] using ht)
  obtain ⟨ω,hw,good⟩ := chooseRawUnits K rank bound eps eps0 N large
    (addresses g n) (rowLaw E mass) tests slab addresses_nodup (fun a _ => law a) amt
    (fun _ => leq) (fun _ => rk) (fun _ h a _ => sp h a)
  have raw (t : Sum (Fin g) ι) (ht : t∈tests) :
      -eps<score (slab t) ω-forecast (rowLaw E mass) (slab t) ∧
       score (slab t) ω-forecast (rowLaw E mass) (slab t)<eps := by
    have k := good t ht
    rwa [forecast_exact _ _ (nn ht)] at k
  have N0 : 0<(N:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le
    (Nat.pow_pos (by decide)) large)
  have ci (i : Fin g) :
      (q:Rat)*(N:Rat)⁻¹≤((sample E ω i).length:Rat)*(N:Rat)⁻¹ ∧
      ((sample E ω i).length:Rat)*(N:Rat)⁻¹≤((q+surplus:Nat):Rat)*(N:Rat)⁻¹ := by
    have mem : Sum.inl i∈tests := List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    have h := raw (.inl i) mem
    change -eps<score (terms N E i) ω-forecast (rowLaw E mass) (terms N E i) ∧
      score (terms N E i) ω-forecast (rowLaw E mass) (terms N E i)<eps at h
    rw [row_score,row_forecast _ _ _ _ (eligibleSize i).1] at h
    have p := minMass i
    have p' := maxMass i
    constructor <;> grind
  have inv := Rat.inv_pos.mpr N0
  have lo i : q≤(sample E ω i).length :=
    Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right (ci i).1 inv)
  have hi i : (sample E ω i).length≤q+surplus :=
    Rat.natCast_le_natCast.mp (Rat.le_of_mul_le_mul_right (ci i).2 inv)
  refine ⟨ω,hw,trim (sample E ω) q surplus colCap (fun i => (nd i).filter _) lo hi money,?_⟩
  intro t ht
  exact raw (.inr t) (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

end BHPT.PathCase.DPair
