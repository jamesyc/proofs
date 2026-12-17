module
public import BHPT.SmallCoreStars

@[expose] public section

/-! Exact passive-label arithmetic of the C normalization. The number
of passive labels is a ceiling of the actual exceptional mass, and
the normalized exceptional guest count need not be at most the number
of active bins. -/
namespace BHPT.SmallCore

def passiveCount (n A : Nat) : Nat :=
  if A=0 then 0 else (A-1)/n+1

@[simp] theorem passive_zero (n A : Nat) : passiveCount n A=0 ↔ A=0 := by
  by_cases h : A=0 <;> simp [passiveCount,h]

theorem passive_round (n A : Nat) (hn : 0<n) :
    A ≤ passiveCount n A*n ∧ (0<A → (passiveCount n A-1)*n < A) := by
  by_cases z : A=0
  · simp [passiveCount,z]
  · let q := (A-1)/n
    let r := (A-1)%n
    have a : q*n+r=A-1 := Nat.div_add_mod' _ _
    have rlt : r<n := Nat.mod_lt _ hn
    have qA : passiveCount n A=q+1 := ite_eq_right z
    rw [qA,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel]
    omega

theorem passive_at_most (n A N : Nat) (hn : 0<n) (fit : A≤N*n) :
    passiveCount n A≤N := by
  by_cases zero : A=0
  · simp [passiveCount,zero]
  · have strict := (passive_round n A hn).2 (Nat.pos_of_ne_zero zero)
    by_cases h : passiveCount n A≤N
    · exact h
    · have le : N ≤ passiveCount n A-1 := by omega
      have le' := Nat.mul_le_mul_right n le
      omega

/-- Remaining active edge mass compared with the number of remaining
original bins, before selecting any donor or exceptional label. -/
theorem active_mean (n A N : Nat) (hn : 0<n) (fit : A≤N*n) :
    let p := passiveCount n A
    let M := N-p
    n*M ≤ N*n-A ∧
    (p=0 → N*n-A=n*M) ∧
    (0<p → N*n-A < n*M+n) := by
  let p := passiveCount n A
  let M := N-p
  have le := passive_at_most n A N hn fit
  have sum : M+p=N := by dsimp [M,p]; omega
  have hsum := congrArg (fun k => n*k) sum
  rw [Nat.mul_add,Nat.mul_comm n N,Nat.mul_comm n p] at hsum
  have covered := (passive_round n A hn).1
  change A≤p*n at covered
  change n*M ≤ N*n-A ∧ (p=0 → N*n-A=n*M) ∧ (0<p → N*n-A<n*M+n)
  refine ⟨by omega,?_,?_⟩
  · intro pzero
    have hz := (passive_zero n A).mp pzero
    rw [hz,Nat.sub_zero]
    have pnil : p*n=0 := by rw [pzero,Nat.zero_mul]
    omega
  · intro ppos
    have aPos : 0<A := by
      by_cases a0 : A=0
      · exact False.elim (Nat.ne_of_gt ppos ((passive_zero n A).mpr a0))
      · exact Nat.pos_of_ne_zero a0
    have strict := (passive_round n A hn).2 aPos
    have id : p*n=(p-1)*n+n := by
      have aa : (p-1)+1=p := by omega
      calc
        _ = ((p-1)+1)*n := by rw [aa]
        _ = _ := by rw [Nat.add_mul,Nat.one_mul]
    change (p-1)*n<A at strict
    omega

/-- In a family with at most one short guest, the mass in the long ones
pays for at least m-1 half-budgets. No rounding of n/2 is needed:
every long guest pays strictly more than n after doubling. -/
theorem normalized_count_mass (size : Fin m → Nat) (n : Nat)
    (oneShort : ∀ i j, size i≤n/2 → size j≤n/2 → i=j) :
    (m-1)*n ≤ 2*Series size := by
  let E := List.finRange m
  let pred : Fin m→Bool := fun i => decide (size i≤n/2)
  let S := E.filter pred
  let L := E.filter fun i => !pred i
  have part : S.length+L.length=m := by
    have h := Graph.length_filter_split E pred
    simpa only [S,L,E,List.length_finRange] using h
  have atMost : S.length≤1 := by
    by_cases empty : S=[]
    · simp [empty]
    · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
      have sx : size x≤n/2 := of_decide_eq_true (List.mem_filter.mp hx).2
      have singleton : S ⊆ [x] := by
        intro y hy
        have sy : size y≤n/2 := of_decide_eq_true (List.mem_filter.mp hy).2
        simpa only [List.mem_singleton] using oneShort y x sy sx
      have nd : S.Nodup := (List.nodup_finRange _).filter _
      simpa only [List.length_singleton] using nd.length_le_of_subset singleton
  have bulk : (m-1)≤L.length := by omega
  have massLong : n*L.length ≤ 2*mass L size := by
    have h := DegreeLedger.sum_map_le L (fun _ => n) (fun i => 2*size i) (by
      intro i hi
      have v : ¬size i≤n/2 := by simpa [pred] using (List.mem_filter.mp hi).2
      omega)
    change mass L (fun _ => n)≤mass L (fun i => 2*size i) at h
    rwa [mass_const,mass_scale] at h
  have smallLoss : mass L size≤Series size := by
    change (((E.filter fun i => !pred i).map size).sum) ≤ _
    rw [DegreeLedger.sum_filter_as_weight]
    have h := DegreeLedger.sum_map_le E (fun i => if !pred i then size i else 0)
       size (fun i _ => by split <;> omega)
    change _ ≤ mass E size at h
    simpa [E,mass_finRange] using h
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left n bulk)
    (Nat.le_trans massLong (Nat.mul_le_mul_left 2 smallLoss))

/-- Exactly the count bounds required before placing sparse ordinary
guests. In particular the upper bound is 2p+1, not p. -/
theorem ordinary_count_window (size : Fin m → Nat) (n : Nat) (hn : 0<n)
    (fit : ∀ i, size i≤n)
    (oneShort : ∀ i j, size i≤n/2 → size j≤n/2 → i=j) :
    let p := passiveCount n (Series size)
    p≤m ∧ m≤2*p+1 := by
  let p := passiveCount n (Series size)
  have mass := series_le size (fun _ => n) fit
  rw [series_const] at mass
  have lo : p≤m := passive_at_most n _ m hn mass
  have covered := (passive_round n (Series size) hn).1
  have h := normalized_count_mass size n oneShort
  have mul : (m-1)*n≤(2*p)*n := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left 2 covered)
  have up := Nat.le_of_mul_le_mul_right mul hn
  exact ⟨lo,by omega⟩

end BHPT.SmallCore
