module
public import BHPT.SmallCoreOwnerProbability
public import BHPT.SmallCoreOwnerCounting

@[expose] public section

/-! Connect native capped traces, actual eight-owner host rows,
and marked tests for simultaneous expansion. -/
namespace BHPT.SmallCore.DiffuseOwner

theorem reached_length {R : ForestRun w n} {tr : List (Fin w)} (live : R.Reached tr) :
    tr.length=n := by
  induction live with
  | finish => rfl
  | step live ih => simp [ih]

def row (tr : List (Fin a)) (x : Fin b) : List (Fin a) := (tr.drop (8*x.val)).take 8

theorem row_length {tr : List (Fin a)} (size : tr.length=8*b) (x : Fin b) :
    (row tr x).length=8 := by
  simp only [row,List.length_take,List.length_drop,size]
  apply Nat.min_eq_left
  have h := x.isLt
  omega

theorem row_nodup {tr : List (Fin a)} (trace : LegalTrace [] tr) (x : Fin b) :
    (row tr x).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j iH jH ij
  have ai : 8*x.val+i<tr.length := by
    simp only [row,List.length_take,List.length_drop] at iH
    omega
  have aj : 8*x.val+j<tr.length := by
    simp only [row,List.length_take,List.length_drop] at jH
    omega
  have si : i<8 := by simp only [row,List.length_take] at iH; omega
  have sj : j<8 := by simp only [row,List.length_take] at jH; omega
  have eq : (8*x.val+i)/8=(8*x.val+j)/8 := by omega
  have val (k : Nat) (hk : k<(row tr x).length) :
      (row tr x)[k]=tr[8*x.val+k]'(by simp only [row,List.length_take,List.length_drop] at hk; omega) := by
    simp only [row,List.getElem_take,List.getElem_drop]
  rw [val i iH,val j jH]
  exact trace.never_repeat_in_row ai aj (by omega) eq

def expansionFlags (X : List (Fin b)) : List Bool :=
  (List.finRange b).flatMap fun i => List.replicate 8 (decide (i∈X))

theorem marks_append (A B : List Bool) : marks (A++B)=marks A+marks B := by
  induction A with
  | nil => simp [marks]
  | cons x A ih =>
    rw [List.cons_append]
    simp only [marks,ih]
    omega

theorem marks_repeat (v : Bool) (n : Nat) :
    marks (List.replicate n v)=if v then n else 0 := by
  induction n with
  | zero => cases v <;> rfl
  | succ n ih => cases v <;> simp [marks,ih,List.replicate_succ,Nat.add_comm]

theorem expansionFlags_length (X : List (Fin b)) : (expansionFlags X).length=8*b := by
  simp only [expansionFlags,List.length_flatMap,List.length_replicate]
  rw [DegreeLedger.sum_map_const,List.length_finRange]

theorem expansionFlags_count (X : List (Fin b)) (nd : X.Nodup) :
    marks (expansionFlags X)=8*X.length := by
  have gen (L : List (Fin b)) :
      marks (L.flatMap (fun i => List.replicate 8 (decide (i∈X))))=
        8*(L.filter (fun i => decide (i∈X))).length := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons,marks_append,marks_repeat,ih,List.filter_cons]
      by_cases h : i∈X <;> simp [h] <;> omega
  have sorted : ((List.finRange b).filter fun i => decide (i∈X)).Perm X := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr
    intro y
    simp
  unfold expansionFlags
  rw [gen,sorted.length_eq]

theorem flag_value (X : List (Fin b)) (i : Nat) (bound : i<(expansionFlags X).length) :
    (expansionFlags X)[i]=decide ((⟨i/8,by have h := expansionFlags_length X; omega⟩ : Fin b)∈X) := by
  let L := List.finRange b
  have H (A : List (Fin b)) (k : Nat) (less : k<(A.flatMap fun x => List.replicate 8 (decide (x∈X))).length) :
      (A.flatMap fun x => List.replicate 8 (decide (x∈X)))[k] =
        decide (A[k/8]'(by
          simp only [List.length_flatMap,List.length_replicate,DegreeLedger.sum_map_const] at less
          omega)∈X) := by
    induction A generalizing k with
    | nil => simp at less
    | cons a A ih =>
      simp only [List.flatMap_cons] at less ⊢
      by_cases small : k<8
      · have leftBound : k<(List.replicate 8 (decide (a∈X))).length := by
          simpa only [List.length_replicate] using small
        simp only [List.getElem_append_left leftBound,List.getElem_replicate]
        have zero : k/8=0 := by omega
        simp only [zero,List.getElem_cons_zero]
      · have rightBound : (List.replicate 8 (decide (a∈X))).length≤k := by
          simp only [List.length_replicate]
          omega
        simp only [List.getElem_append_right rightBound,List.length_replicate]
        have good : k-8<(A.flatMap fun x => List.replicate 8 (decide (x∈X))).length := by
          simp only [List.length_append,List.length_replicate] at less
          omega
        rw [ih (k-8) good]
        have off : k/8=(k-8)/8+1 := by omega
        simp only [off,List.getElem_cons_succ]
  have key := H L i bound
  have e : L[i/8]'(by
      have cap := expansionFlags_length X
      simp only [L,List.length_finRange]
      omega) = (⟨i/8,by have cap := expansionFlags_length X; omega⟩ : Fin b) := by
    apply Fin.ext
    simp [L]
  simp only [e] at key
  exact key

theorem hit_of_members {B tr : List (Fin a)} {flags : List Bool}
    (len : flags.length=tr.length)
    (test : ∀ i (hi : i<flags.length) (hj : i<tr.length),flags[i]=true→tr[i]∈B) :
    hitAll B flags tr=1 := by
  induction flags generalizing tr with
  | nil => rfl
  | cons flag flags ih =>
    rcases tr with _ | ⟨x,tr⟩
    · simp at len
    have rest : flags.length=tr.length := by simpa using len
    have tail := ih rest (fun i hi hj on => test (i+1) (by simpa using hi) (by simpa using hj) on)
    cases flag
    · rw [hitAll_cons_unmarked,tail]
    · have good : x∈B := test 0 (by simp) (by simp) rfl
      rw [hitAll_cons_marked,ite_eq_left good,tail,Rat.one_mul]

def neighborSet (tr : List (Fin a)) (X : List (Fin b)) : List (Fin a) :=
  (List.finRange a).filter fun y => X.any fun x => decide (y∈row tr x)

theorem neighborSet_mem (tr : List (Fin a)) (X : List (Fin b)) (y : Fin a) :
    y∈neighborSet tr X ↔ ∃ x∈X, y∈row tr x := by simp [neighborSet,List.any_eq_true]

theorem expansion_event {tr : List (Fin a)} (size : tr.length=8*b)
    (X : List (Fin b)) (K : List (Fin a)) (covers : neighborSet tr X⊆K) :
    hitAll K (expansionFlags X) tr=1 := by
  apply hit_of_members (by rw [expansionFlags_length,size])
  intro i h₁ h₂ yes
  rw [flag_value X i h₁] at yes
  let x : Fin b := ⟨i/8,by omega⟩
  have inX : x∈X := of_decide_eq_true yes
  apply covers
  apply (neighborSet_mem tr X _).mpr
  have inRow : i-8*x.val<(row tr x).length := by
    rw [row_length size x]
    dsimp [x]
    omega
  refine ⟨x,inX,?_⟩
  have here := List.getElem_mem (n:=i-8*x.val) inRow
  have eq : (row tr x)[i-8*x.val]=tr[i] := by
    simp only [row,List.getElem_drop,List.getElem_take]
    have h : 8*x.val+(i-8*x.val)=i := by dsimp [x]; omega
    simp only [h]
  exact eq ▸ here

theorem expansion_probability {R : ForestRun a (8*b)}
    (floor : Nat) (pos : 0<floor) (live : R.enough floor)
    (X : List (Fin b)) (nd : X.Nodup) (K : List (Fin a)) :
    R.mean (hitAll K (expansionFlags X))≤((K.length:Rat)/(floor:Rat))^(8*X.length) := by
  rw [←expansionFlags_count X nd]
  apply all_marked_probability K (expansionFlags X) (expansionFlags_length X) floor pos live
  · exact Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)))
  · exact Rat.le_refl

end BHPT.SmallCore.DiffuseOwner
