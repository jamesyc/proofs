module
public import BHPT.AtomBulkFinishPattern

@[expose] public section

/-! # One- and two-coordinate priors on ordered tree histories

We keep the parent's actual position in the ordered history. An
extension propagates all old joints by normalization; the new joint
is the directed law of the attached edge. No independence of a
vertex from its parent is presumed. A complete unrestricted Markov
history can therefore be tested by the same words used for the
physical assignment table.
-/

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v : Nat} {p : Rat}

namespace BulkPattern

def single : Nat→Nat→Fin v→BulkPattern v
  | 0,_,_ => []
  | n+1,0,y => some y :: List.replicate n none
  | n+1,i+1,y => none :: single n i y

def double : Nat→Nat→Nat→Fin v→Fin v→BulkPattern v
  | 0,_,_,_,_ => []
  | n+1,0,j+1,y,z => some y :: single n j z
  | n+1,i+1,j+1,y,z => none :: double n i j y z
  | _+1,_,0,_,_ => []

private theorem rep_clear (n : Nat) :
    pins (List.replicate n (none : Option (Fin v)))=[] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,pins,List.filterMap_cons,id_eq] using ih

private theorem clear_ok (X : Trace v) :
    fits (List.replicate X.length none) X = true := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change restrict (fun _ => true) _ _=true
    rw [List.length_cons,List.replicate_succ,restrict]
    rw [Bool.and_eq_true]
    exact ⟨ih,rfl⟩

theorem single_size (n i : Nat) (y : Fin v) (h : i<n) :
    (single n i y).length=n ∧ pins (single n i y)=[y] := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [single,List.length_cons,List.length_replicate]
      exact ⟨trivial,congrArg (y::·) (rep_clear n)⟩
    | succ i =>
      have a := ih i (by omega)
      exact ⟨congrArg Nat.succ a.1,a.2⟩

theorem double_size (n i j : Nat) (y z : Fin v) (ij : i<j) (h : j<n) :
    (double n i j y z).length=n ∧ pins (double n i j y z)=[y,z] := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have a := single_size n j z (by omega)
        exact ⟨congrArg Nat.succ a.1,congrArg (y::·) a.2⟩
      | succ i =>
        have a := ih i j (by omega) (by omega)
        exact ⟨congrArg Nat.succ a.1,a.2⟩

theorem fits_single (X : Trace v) (i : Nat) (y : Fin v) (h : i<X.length) :
    fits (single X.length i y) X=decide (X[i]?=some y) := by
  induction X generalizing i with
  | nil => cases h
  | cons x X ih =>
    cases i with
    | zero =>
      change (fits (List.replicate X.length none) X && agrees x (some y)) = decide ((x::X)[0]?=some y)
      rw [clear_ok]
      simp [agrees]
    | succ i =>
      change (fits (single X.length i y) X && true) = decide (X[i]?=some y)
      rw [Bool.and_true]
      exact ih i (Nat.lt_of_succ_lt_succ h)

theorem fits_double (X : Trace v) (i j : Nat) (y z : Fin v)
    (ij : i<j) (h : j<X.length) :
    indicator (fits (double X.length i j y z) X)=atPos i y X*atPos j z X := by
  induction X generalizing i j with
  | nil => cases h
  | cons x X ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        change indicator (fits (single X.length j z) X && agrees x (some y)) =
          atPos 0 y (x::X)*atPos j z X
        rw [fits_single _ _ _ (Nat.lt_of_succ_lt_succ h)]
        by_cases a : x=y <;> simp [atPos,agrees,indicator,a,Rat.one_mul,Rat.zero_mul]
      | succ i =>
        change indicator (fits (double X.length i j y z) X && true) =
          atPos i y X*atPos j z X
        rw [Bool.and_true]
        exact ih i j (Nat.lt_of_succ_lt_succ ij) (Nat.lt_of_succ_lt_succ h)

def price (R : List (RevealStep v p)) (H : BulkPattern v) : Rat :=
  ((labelTuples v R.length).map fun X => BulkPrior.point R X * indicator (fits H X)).sum

theorem price_single (R : List (RevealStep v p)) (i : Nat) (y : Fin v) (h : i<R.length) :
    price R (single R.length i y) = traceMarginal (BulkPrior.histories R) i y := by
  rw [price,traceMarginal,←BulkPrior.point_mean]
  apply congrArg List.sum
  apply List.map_congr_left
  intro X m
  have l := label_tuple_length m
  rw [←l,fits_single _ _ _ (by omega)]
  rfl

theorem price_double (R : List (RevealStep v p)) (i j : Nat) (y z : Fin v)
    (ij : i<j) (h : j<R.length) :
    price R (double R.length i j y z)=tracePair (BulkPrior.histories R) i j y z := by
  rw [price,tracePair,←BulkPrior.point_mean]
  apply congrArg List.sum
  apply List.map_congr_left
  intro X m
  have l := label_tuple_length m
  rw [←l,fits_double _ _ _ _ _ ij (by omega)]

end BulkPattern

/-- `arcs` records (child, parent, parent's polarity); a parent
is always an older position, so comes later in the reverse trace. -/
structure BulkGrowth (E : EdgeLaw v) (p : Rat) where
  side : List Bool
  steps : List (RevealStep v p)
  size : steps.length=side.length
  actual : IdealTrace E side
  history : BulkPrior.histories steps=actual.histories
  arcs : List (Nat × Nat × Bool)
  ordered : ∀ a∈arcs, a.1<a.2.1 ∧ a.2.1<steps.length
  joint : ∀ a∈arcs,∀ y z,
    tracePair actual.histories a.2.1 a.1 y z =
      (E.orient a.2.2).joint (y,z)/((v:Rat)*(v:Rat))

namespace BulkGrowth
variable {E : EdgeLaw v}

def root (B : TrialBounds E p) (b : Bool) : BulkGrowth E p where
  side := [b]
  steps := [firstTrial (E.orient b) B.order_pos p (B.point b)]
  size := rfl
  actual := IdealTrace.root E B b
  history := by rw [BulkPrior.histories_cons]; rfl
  arcs := []
  ordered := by simp
  joint := by simp

def shift (a : Nat × Nat × Bool) := (a.1+1,a.2.1+1,a.2.2)

def extend (T : BulkGrowth E p) (B : TrialBounds E p) (parent : Fin T.side.length) :
    BulkGrowth E p where
  side := (!T.side[parent.val])::T.side
  steps := childKernel E B T.side[parent.val] parent.val :: T.steps
  size := congrArg Nat.succ T.size
  actual := T.actual.extend E B parent
  history := by rw [BulkPrior.histories_cons,T.history]; rfl
  arcs := (0,parent.val+1,T.side[parent.val]) :: T.arcs.map shift
  ordered := by
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · have h := parent.isLt
      simp only [List.length_cons,T.size]
      omega
    · obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
      have old := T.ordered b k
      exact ⟨Nat.succ_lt_succ old.1,Nat.succ_lt_succ old.2⟩
  joint := by
    intro a m y z
    rcases List.mem_cons.mp m with rfl|m
    · exact T.actual.extend_joint E B parent y z
    · obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
      exact (trace_pair_old T.actual.histories (childKernel E B T.side[parent.val] parent.val)
        b.2.1 b.1 y z).trans (T.joint b k y z)

open BulkPattern

theorem slot (T : BulkGrowth E p) (x : Fin T.side.length) (y : Fin v) :
    price T.steps (single T.steps.length x.val y) = (E.orient T.side[x.val]).onHost y := by
  rw [price_single _ _ _ (by rw [T.size]; exact x.isLt),T.history]
  exact T.actual.marginal x y

theorem adjacent (T : BulkGrowth E p) (a : Nat × Nat × Bool) (m : a∈T.arcs)
    (y z : Fin v) :
    price T.steps (double T.steps.length a.1 a.2.1 z y) =
      (E.orient a.2.2).joint (y,z)/((v:Rat)*(v:Rat)) := by
  have old := T.ordered a m
  rw [price_double _ _ _ _ _ old.1 old.2,T.history,←T.joint a m]
  unfold tracePair
  apply congrArg (traceMean T.actual.histories)
  exact funext (fun _ => Rat.mul_comm ..)

end BulkGrowth
end BHPT.AtomPrep
