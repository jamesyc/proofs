module
public import BHPT.SmallCoreSafeScale

@[expose] public section

/-! Elementary explicit subset counts for the owner expansion union
bound. The factorial loss is proved directly by dyadic splitting. -/
namespace BHPT.SmallCore.DiffuseOwner

def selectionCount : Nat→Nat→Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => selectionCount n k+selectionCount n (k+1)

def selections : (L : List α)→Nat→List (List α)
  | _,0 => [[]]
  | [],_+1 => []
  | x::L,k+1 => ((selections L k).map (List.cons x))++selections L (k+1)

theorem selections_size (L : List α) (k : Nat) : (selections L k).length=selectionCount L.length k := by
  induction L generalizing k with
  | nil => cases k <;> simp [selections,selectionCount]
  | cons a L ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [selections,List.length_append,List.length_map,ih,ih]
      rfl

theorem selections_cover {A L : List α} (h : A.Sublist L) :
    A∈selections L A.length := by
  induction h with
  | slnil => simp [selections]
  | cons e h ih =>
    rename_i s t
    cases s with
    | nil => simp [selections]
    | cons z zs =>
      rw [List.length_cons,selections]
      exact List.mem_append_right _ ih
  | cons_cons e h ih =>
    rw [List.length_cons,selections]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem selections_sound {A L : List α} {k : Nat} (h : A∈selections L k) :
    A.length=k ∧ A.Sublist L := by
  induction L generalizing k A with
  | nil =>
    cases k
    · simp [selections] at h
      subst A
      exact ⟨rfl,List.Sublist.refl _⟩
    · simp [selections] at h
  | cons e L ih =>
    cases k
    · simp [selections] at h
      subst A
      exact ⟨rfl,List.nil_sublist _⟩
    · rw [selections] at h
      rcases List.mem_append.mp h with a | a
      · obtain ⟨Q,qm,rfl⟩ := List.mem_map.mp a
        have q := ih qm
        exact ⟨by simp [q.1],q.2.cons_cons e⟩
      · have q := ih a
        exact ⟨q.1,q.2.cons e⟩

theorem selection_balance (n k : Nat) :
    (k+1)*selectionCount (n+1) (k+1)=(n+1)*selectionCount n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [selectionCount]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [Nat.zero_add,Nat.one_mul,selectionCount] at h ⊢
      omega
    | succ k =>
      have a := ih (k+1)
      have c := ih k
      change (k+2)*(selectionCount (n+1) (k+1)+selectionCount (n+1) (k+2)) =
        (n+2)*selectionCount (n+1) (k+1)
      have recEq : selectionCount (n+1) (k+1)=selectionCount n k+selectionCount n (k+1) := rfl
      have splitOnce : (k+2)*selectionCount (n+1) (k+1) =
          (k+1)*selectionCount (n+1) (k+1)+selectionCount (n+1) (k+1) :=
        Nat.succ_mul _ _
      rw [Nat.mul_add,splitOnce,c,a]
      calc
        ((n+1)*selectionCount n k + selectionCount (n+1) (k+1)) +
            (n+1)*selectionCount n (k+1) =
          (n+1)*(selectionCount n k+selectionCount n (k+1)) + selectionCount (n+1) (k+1) := by
            rw [Nat.mul_add]
            omega
        _ = (n+2)*selectionCount (n+1) (k+1) := by
          rw [←recEq]
          exact (Nat.succ_mul _ _).symm

def fac : Nat→Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

theorem fac_positive (n : Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem selection_factorial_bound (n k : Nat) :
    selectionCount n k*fac k≤n^k := by
  induction n generalizing k with
  | zero => cases k <;> simp [selectionCount,fac]
  | succ n ih =>
    cases k with
    | zero => simp [selectionCount,fac]
    | succ k =>
      have monotone := Nat.pow_le_pow_left (Nat.le_succ n) k
      have lt := Nat.le_trans (ih k) monotone
      calc
        selectionCount (n+1) (k+1)*fac (k+1) =
            ((k+1)*selectionCount (n+1) (k+1))*fac k := by
              rw [fac,Nat.mul_left_comm,Nat.mul_assoc]
        _ = (n+1)*(selectionCount n k*fac k) := by rw [selection_balance,Nat.mul_assoc]
        _ ≤ (n+1)*(n+1)^k := Nat.mul_le_mul_left _ lt
        _ = (n+1)^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]

theorem fac_split (n k : Nat) : fac n*(n+1)^k≤fac (n+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change fac n*(n+1)^(k+1) ≤ (n+k+1)*fac (n+k)
    rw [Nat.pow_succ,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ih)
      (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega))

theorem fac_eight (n : Nat) : n^n≤8^n*fac n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nSmall : n<2
    · have e : n=0∨n=1 := by omega
      rcases e with rfl | rfl <;> decide
    · let m := n/2
      let h := n-m
      have a : m+h=n := by omega
      have hm : m<n := by omega
      have k : h≤m+1 := by omega
      have thin : h≤2*m := by omega
      have thick : n≤2*h := by omega
      have pow1 : h^m≤(2*m)^m := Nat.pow_le_pow_left thin _
      have pow2 : (2*m)^m≤16^m*fac m := by
        have p := Nat.mul_le_mul_left (2^m) (ih m hm)
        rw [Nat.mul_pow,show 16^m=(2:Nat)^m*8^m from Nat.mul_pow 2 8 m,Nat.mul_assoc]
        exact p
      have pow3 : 16^m≤4^n := by
        have n' : 2*m≤n := by omega
        rw [show 16^m=(4:Nat)^(2*m) by rw [Nat.pow_mul]]
        exact Nat.pow_le_pow_right (by decide) n'
      have hbound : h^m≤4^n*fac m :=
        Nat.le_trans pow1 (Nat.le_trans pow2 (Nat.mul_le_mul_right _ pow3))
      have ff : fac m*h^h≤fac n := by
        rw [←a]
        have up := Nat.pow_le_pow_left k h
        exact Nat.le_trans (Nat.mul_le_mul_left _ up) (fac_split m h)
      calc
        n^n ≤ (2*h)^n := Nat.pow_le_pow_left thick _
        _ = 2^n*(h^m*h^h) := by rw [Nat.mul_pow,←Nat.pow_add,a]
        _ ≤ 2^n*((4^n*fac m)*h^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbound)
        _ = 8^n*(fac m*h^h) := by
          calc
            _ = (2^n*4^n)*(fac m*h^h) := by ac_rfl
            _ = _ := by rw [←Nat.mul_pow]
        _ ≤ 8^n*fac n := Nat.mul_le_mul_left _ ff

theorem explicit_subset_bound (n k : Nat) :
    selectionCount n k*k^k≤(8*n)^k := by
  have a := Nat.mul_le_mul_left (selectionCount n k) (fac_eight k)
  rw [Nat.mul_left_comm] at a
  have b := Nat.mul_le_mul_left (8^k) (selection_factorial_bound n k)
  exact Nat.le_trans a (by rwa [←Nat.mul_pow] at b)

end BHPT.SmallCore.DiffuseOwner
