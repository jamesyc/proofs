module
public import BHPT.NibbleCommonRound
public import BHPT.PathCaseMultiplicityKernel

@[expose] public section

/-! Keep the original round's quantitative success probability; an
existential good matching alone cannot be intersected with test 5. -/
namespace BHPT.Nibble
open BHPT.Coins BHPT.Binary
variable {v m : Nat} {G : Hypergraph v m}

theorem dyadic_loss_times_order (N K t : Nat) (N2 : 2≤N) (ht : t≤N^K) :
    (N:Rat)*((t:Rat)*(dyadicLoss N K+dyadicLoss N K))≤1 := by
  let h := N.log2+1
  have m : N≤2^h := Nat.le_of_lt (Nat.lt_log2_self (n:=N))
  have h2 : 2≤h := by
    have z := (Nat.le_log2 (show N≠0 by omega) (k:=1)).mpr (by simpa using N2)
    change 2≤N.log2+1
    omega
  have a : t≤(2:Nat)^(K*h) := by
    rw [Nat.mul_comm K h,Nat.pow_mul]
    exact Nat.le_trans ht (Nat.pow_le_pow_left m K)
  have b : 8≤(2:Nat)^(2*h) :=
    Nat.le_trans (by decide : 8≤2^3) (Nat.pow_le_pow_right (by decide) (by omega))
  have e : N*(t*8)≤2^dyadicOrder N K := by
    calc
      _ ≤ (2:Nat)^h*((2:Nat)^(K*h)*(2:Nat)^(2*h)) := Nat.mul_le_mul m (Nat.mul_le_mul a b)
      _ = _ := by
        rw [←Nat.pow_add,←Nat.pow_add]
        congr 1
        change h+(K*h+2*h)=(K+3)*h
        rw [Nat.add_mul]
        omega
  have z := Rat.natCast_le_natCast.mpr e
  let P : Rat := ((2:Nat)^dyadicOrder N K:Nat)
  have p0 : 0<P := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have eq : dyadicLoss N K=4/P := by simp [P,dyadicLoss,Rat.natCast_pow]
  rw [eq]
  apply Rat.le_of_mul_le_mul_right _ p0
  have z' : (N:Rat)*((t:Rat)*8)≤P := by simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using z
  have w := Rat.div_mul_cancel (a:=(4:Rat)) (Rat.ne_of_gt p0)
  grind

def roundFail (S : State G) {B : Nat} {R₀ R₁ : Rat}
    (p : Address v m→Rat) (T : List (RoundWatch G B R₀ R₁)) (ω : Address v m→Bool) : Bool :=
  (T.flatMap fun t=>[(t,true),(t,false)]).any fun z =>
    decide (watchSlack z.1≤signed z.2 (watchScore S z.1) ω-
      expectation p (addresses v m) (signed z.2 (watchScore S z.1)))

theorem round_fail_probability (S : State G) (p : Address v m→Rat) (law : ∀ a,0≤p a ∧ p a≤1)
    (B : Nat) (b0 : 1≤B) (rank : ∀ e,(G.support e).length≤B)
    (R₀ R₁ : Rat) (r₀ : 0≤R₀) (r₁ : 0≤R₁)
    (read_rate : ∀ x,(((addresses v m).filter fun a => decide (x∈readSites G a)).map p).sum≤R₀)
    (marks : ∀ x,((markedPositions S [x]).map fun e => p (.inl e)).sum≤R₁)
    (zero : ∀ e,(G.support e).all S.active=false → p (.inl e)=0)
    (N K : Nat) (N2 : 2≤N) (T : List (RoundWatch G B R₀ R₁))
    (many : T.length≤N^K)
    (small : ∀ w∈T,watchCost w≤dyadicLoss N K) :
    expectation p (addresses v m) (fun ω=>indicator (roundFail S p T ω))≤1/(N:Rat) := by
  let U := addresses v m
  let Tags := T.flatMap fun t=>[(t,true),(t,false)]
  let bad (z : RoundWatch G B R₀ R₁×Bool) (ω : Address v m→Bool) :=
    decide (watchSlack z.1≤signed z.2 (watchScore S z.1) ω-
      expectation p U (signed z.2 (watchScore S z.1)))
  have tail (z) (hz : z∈Tags) :
      expectation p U (fun ω=>indicator (bad z ω))≤dyadicLoss N K := by
    obtain ⟨t,ht,hs⟩ := List.mem_flatMap.mp hz
    have hz' : z.1=t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      exact hs.elim (fun h=>congrArg Prod.fst h) (fun h=>congrArg Prod.fst h)
    apply Rat.le_trans _ (small t ht)
    change expectation p U (upperEvent (signed z.2 (watchScore S z.1))
      (expectation p U (signed z.2 (watchScore S z.1))) (watchSlack z.1))≤watchCost t
    rw [hz']
    cases t with
    | inl w =>
      exact signed_stock_tail S w.terms p law B R₀ w.charge r₀ w.charge0 w.row
        (fun a=>by cases a with | inl e=>exact rank e | inr x=>exact b0)
        read_rate w.q w.jump w.variance z.2
    | inr w =>
      exact mixed_test_tail S w.terms w.sites z.2 w.site_nd B w.degree b0 rank w.local_rank
        w.local_degree w.covers w.bound w.bound1 w.boxes p law R₁ r₁ marks zero w.q₀ w.q₁
        w.jump₀ w.jump₁ w.variance₀ w.variance₁
  apply Rat.le_trans (union_bound p U (fun a _=>law a) Tags bad)
  have b := rat_sum_map_le Tags _ _ tail
  change _ ≤ (List.map (fun z : RoundWatch G B R₀ R₁×Bool=>dyadicLoss N K) Tags).sum at b
  have e :
      (List.map (fun z : RoundWatch G B R₀ R₁×Bool=>dyadicLoss N K) Tags).sum=
        (T.length:Rat)*(dyadicLoss N K+dyadicLoss N K) := by
    have len : Tags.length=2*T.length := by
      change (T.flatMap fun t=>[(t,true),(t,false)]).length=_
      clear b tail small many
      induction T with
      | nil => rfl
      | cons x T ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
          List.length_nil,ih]; omega
    rw [rat_sum_const,len,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  rw [e] at b
  apply Rat.le_trans b
  have N0 := Rat.natCast_pos.mpr (show 0<N by omega)
  apply Rat.le_of_mul_le_mul_right _ N0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt N0),Rat.mul_comm]
  exact dyadic_loss_times_order N K T.length N2 many

end BHPT.Nibble
