module
public import BHPT.SmallCoreLedger
public import BHPT.DegreeLedger

@[expose] public section

/-! The integer part of the bin-head capacity lemma. No continuous
averaging, no rounded mean, and no dependent layout of special bins. -/

namespace BHPT.SmallCore

def mass (L : List α) (w : α → Nat) : Nat := (L.map w).sum

theorem mass_const (L : List α) (a : Nat) :
    mass L (fun _ => a) = a*L.length :=
  DegreeLedger.sum_map_const L a

theorem mass_scale (L : List α) (a : Nat) (w : α → Nat) :
    mass L (fun x => a*w x) = a*mass L w := by
  induction L with
  | nil => simp [mass]
  | cons x L ih => simp [mass,← Nat.mul_add,show (List.map (fun x => a*w x) L).sum = a*(List.map w L).sum from ih]

theorem mass_add (L : List α) (f g : α → Nat) :
    mass L (fun x => f x+g x) = mass L f+mass L g :=
  Graph.sum_map_add L f g

theorem cross_average (X Y : List α) (w : α → Nat) (n : Nat)
    (span : ∀ x ∈ X, ∀ y ∈ Y, w x ≤ w y+n) :
    Y.length * mass X w ≤ X.length * mass Y w + n*X.length*Y.length := by
  have row (x : α) (hx : x ∈ X) :
      Y.length * w x ≤ mass Y w + n*Y.length := by
    have le := DegreeLedger.sum_map_le Y (fun _ => w x) (fun y => w y+n) (span x hx)
    change mass Y (fun _ => w x) ≤ mass Y (fun y => w y+n) at le
    rwa [mass_const,mass_add,mass_const,Nat.mul_comm (w x)] at le
  have le := DegreeLedger.sum_map_le X (fun x => Y.length*w x)
    (fun _ => mass Y w+n*Y.length) row
  change mass X (fun x => Y.length*w x) ≤ mass X (fun _ => mass Y w+n*Y.length) at le
  rw [mass_scale,mass_const,Nat.add_mul] at le
  simpa only [Nat.mul_comm (mass Y w) X.length,
    show n*Y.length*X.length = n*X.length*Y.length by ac_rfl] using le

theorem mass_slack (X : List α) (w : α → Nat) (n : Nat)
    (bounded : ∀ x ∈ X, w x ≤ 2*n) :
    mass X (fun x => 2*n-w x) + mass X w = 2*n*X.length := by
  rw [← mass_add,← mass_const X (2*n)]
  unfold mass
  exact congrArg List.sum (List.map_congr_left (fun x hx => by
    have hi := bounded x hx
    omega))

private theorem capacity_when_exact (j m n s : Nat)
    (a : m*s ≥ n*j*j) (maxj : j ≤ m) (hm : m = 2*n+1) :
    Edge.capacity j ≤ s := by
  by_cases zero : j = 0
  · subst j
    exact Nat.zero_le _
  have step : (j-1)+1 = j := by omega
  have jprod : j*(j-1)+j = j*j := by
    calc
      _ = j*((j-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [step]
  have gap : m*(j-1) ≤ 2*n*j := by
    have le : j-1 ≤ 2*n := by omega
    rw [hm,Nat.add_mul,Nat.one_mul,Nat.mul_comm (2*n) (j-1)]
    have eq : 2*n*j = (j-1)*(2*n) + 2*n := by
      calc
        _ = ((j-1)+1)*(2*n) := by rw [step,Nat.mul_comm]
        _ = _ := by simp [Nat.add_mul]
    omega
  have gap' := Nat.mul_le_mul_right j gap
  have twice := Nat.mul_le_mul_left 2 a
  have hCap := congrArg (fun x => m*x) (Edge.twice_capacity j)
  have aj : m*(j*(j-1)) ≤ 2*(n*j*j) := by
    calc
      _ = (m*(j-1))*j := by ac_rfl
      _ ≤ (2*n*j)*j := gap'
      _ = _ := by ac_rfl
  have both : m*(2*Edge.capacity j) ≤ m*(2*s) := by
    rw [hCap]
    calc
      _ ≤ 2*(n*j*j) := aj
      _ ≤ 2*(m*s) := twice
      _ = _ := by ac_rfl
  have hmpos : 0 < m := by omega
  have inner := Nat.le_of_mul_le_mul_left both hmpos
  omega

private theorem capacity_when_passive (j m n s : Nat)
    (a : n*j*j ≤ m*s + n*j) (hm : 0 < m) (hm' : m ≤ 2*n) :
    Edge.capacity j ≤ s := by
  by_cases zero : j = 0
  · subst j
    exact Nat.zero_le _
  have step : (j-1)+1 = j := by omega
  have split : n*j*j = n*j*(j-1) + n*j := by
    calc
      _ = n*j*((j-1)+1) := by rw [step]
      _ = _ := by simp [Nat.mul_add]
  rw [split] at a
  have smaller : n*j*(j-1) ≤ m*s := by omega
  have size := Nat.mul_le_mul_right (j*(j-1)) hm'
  have twice := Nat.mul_le_mul_left 2 smaller
  have hCap := congrArg (fun x => m*x) (Edge.twice_capacity j)
  have both : m*(2*Edge.capacity j) ≤ m*(2*s) := by
    rw [hCap]
    calc
      _ ≤ (2*n)*(j*(j-1)) := size
      _ = 2*(n*j*(j-1)) := by ac_rfl
      _ ≤ 2*(m*s) := twice
      _ = _ := by ac_rfl
  have inner := Nat.le_of_mul_le_mul_left both hm
  omega

/-- The two actual mean/load alternatives in Capacity-cuts §2 imply
enough head capacity on every subfamily of bin labels. `X` is the
queried subset and `Y` its complement in the original bin roster. -/
theorem bin_head_cut (X Y : List α) (w : α → Nat) (n : Nat)
    (bounded : ∀ x ∈ X, w x ≤ 2*n)
    (span : ∀ x ∈ X, ∀ y ∈ Y, w x ≤ w y+n)
    (mean : let M := X.length+Y.length
      (M=2*n+1 ∧ mass X w+mass Y w ≤ n*M) ∨
      (0<M ∧ M≤2*n ∧ mass X w+mass Y w ≤ n*M+n)) :
    Edge.capacity X.length ≤ mass X (fun x => 2*n-w x) := by
  let j := X.length
  let k := Y.length
  let M := j+k
  let A := mass X w
  let C := mass Y w
  let S := mass X (fun x => 2*n-w x)
  change Edge.capacity j ≤ S
  change (M=2*n+1 ∧ A+C ≤ n*M) ∨ (0<M ∧ M≤2*n ∧ A+C ≤ n*M+n) at mean
  have cross : k*A ≤ j*C+n*j*k := cross_average X Y w n span
  have spend : S+A = 2*n*j := mass_slack X w n bounded
  have spend' := congrArg (fun a => M*a) spend
  rw [Nat.mul_add] at spend'
  have bound : M*A ≤ j*(A+C)+n*j*k := by
    change (j+k)*A ≤ _
    rw [Nat.add_mul,Nat.mul_add]
    omega
  have identity : M*(2*n*j) = n*j*M + n*j*k + n*j*j := by
    change (j+k)*(2*n*j) = n*j*(j+k) + n*j*k + n*j*j
    rw [Nat.add_mul j k, Nat.mul_add (n*j)]
    have e₁ : j*(2*n*j) = 2*(n*j*j) := by ac_rfl
    have e₂ : k*(2*n*j) = 2*(n*j*k) := by ac_rfl
    rw [e₁,e₂]
    omega
  rcases mean with ⟨exactM,hmass⟩ | ⟨mpos,mupper,hmass⟩
  · apply capacity_when_exact j M n S ?_ (Nat.le_add_right ..) exactM
    have le : j*(A+C) ≤ n*j*M := by
      calc
        _ ≤ j*(n*M) := Nat.mul_le_mul_left j hmass
        _ = _ := by ac_rfl
    rw [identity] at spend'
    omega
  · apply capacity_when_passive j M n S ?_ mpos mupper
    have le : j*(A+C) ≤ n*j*M+n*j := by
      calc
        _ ≤ j*(n*M+n) := Nat.mul_le_mul_left j hmass
        _ = j*(n*M)+j*n := Nat.mul_add ..
        _ = _ := by ac_rfl
    rw [identity] at spend'
    omega

end BHPT.SmallCore
