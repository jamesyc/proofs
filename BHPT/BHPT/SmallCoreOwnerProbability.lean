module
public import BHPT.SmallCoreOwnerRun
public import BHPT.SmallCoreSafeScale

@[expose] public section

/-! Exact all-mark bounds under an adaptive owner draw law. The
target owner set can depend arbitrarily on the earlier completed
prefix, as required by the common-owner test. -/
namespace BHPT.SmallCore.DiffuseOwner

def marks : List Bool→Nat
  | [] => 0
  | a::L => (if a then 1 else 0)+marks L

def hitAll (B : List (Fin w)) : List Bool→List (Fin w)→Rat
  | [], _ => 1
  | _::_, [] => 0
  | a::L, x::T => if a && !decide (x∈B) then 0 else hitAll B L T

theorem hitAll_cons_unmarked (B : List (Fin w)) (L : List Bool) (a : Fin w) (tr : List (Fin w)) :
    hitAll B (false::L) (a::tr)=hitAll B L tr := rfl

theorem hitAll_cons_marked (B : List (Fin w)) (L : List Bool) (a : Fin w) (tr : List (Fin w)) :
    hitAll B (true::L) (a::tr) = (if a∈B then (1:Rat) else 0)*hitAll B L tr := by
  by_cases h : a∈B <;> simp [hitAll,h,Rat.one_mul,Rat.zero_mul]

theorem all_marked_probability {R : ForestRun w n} (B : List (Fin w)) (L : List Bool)
    (len : L.length=n) (floor : Nat) (positive : 0<floor) (enough : R.enough floor)
    (q : Rat) (q0 : 0≤q) (bound : (B.length:Rat)/(floor:Rat)≤q) :
    R.mean (hitAll B L)≤q^(marks L) := by
  induction R generalizing L with
  | finished =>
    have equ := List.length_eq_zero_iff.mp len
    subst L
    simp only [ForestRun.mean,hitAll,marks,Rat.pow_zero]
    exact Rat.le_refl
  | @draw n A pos nd next ih =>
    rcases L with _ | ⟨a,L⟩
    · simp at len
    have len' : L.length=n := by simpa only [List.length_cons,Nat.succ.injEq] using len
    have cap (v : {x : Fin w // x∈A}) : (next v).mean (hitAll B L)≤q^marks L :=
      ih v L len' (enough.2 v)
    have ap : 0<A.attach.length := by simpa only [List.length_attach] using pos
    cases a
    · simp only [marks,Bool.false_eq_true,ite_false,Nat.zero_add,ForestRun.mean,hitAll_cons_unmarked]
      exact Rat.le_trans (forestAverage_mono A.attach _ _ (fun v _ => cap v))
        (by rw [forestAverage_const _ ap]; exact Rat.le_refl)
    · have exp (v : {x : Fin w // x∈A}) :
        (next v).mean (fun tr => hitAll B (true::L) (v.val::tr)) =
          (if v.val∈B then (1:Rat) else 0)*(next v).mean (hitAll B L) := by
        rw [show (fun tr => hitAll B (true::L) (v.val::tr)) =
          (fun tr => (if v.val∈B then (1:Rat) else 0)*hitAll B L tr) from
            funext (hitAll_cons_marked B L v.val)]
        exact (next v).mean_scale (hitAll B L) _
      have h (v : Fin w) : (if v∈B then (1:Rat) else 0)*q^marks L =
          if v∈B then q^marks L else 0 := by split <;> simp only [Rat.one_mul,Rat.zero_mul]
      have all : (ForestRun.draw A pos nd next).mean (hitAll B (true::L))≤
          forestAverage A.attach (fun v => if v.val∈B then q^marks L else 0) := by
        simp only [ForestRun.mean,exp]
        apply forestAverage_mono
        intro v _
        rw [←h]
        exact Rat.mul_le_mul_of_nonneg_left (cap v) (by split <;> decide)
      rw [forestAverage_project A (fun v => if v∈B then q^marks L else 0),forestAverage_hit] at all
      have prob := Rat.le_trans (forestHitMass_bound A B nd floor positive enough.1) bound
      have over := Rat.mul_le_mul_of_nonneg_left prob (Rat.pow_nonneg (n:=marks L) q0)
      change _≤q^(1+marks L)
      rw [Nat.add_comm 1 (marks L),Rat.pow_succ]
      exact Rat.le_trans all over

/-- Choose the targeted owner set from the completed prefix. Its size
bound is deterministic; no independence from that prefix is assumed. -/
theorem completed_prefix_probability {R : ForestRun w n}
    (k : Nat) (within : k≤n) (old : List (Fin w)) (capture : List (Fin w)→List (Fin w))
    (cap : Nat) (captureSize : ∀ h,(capture h).length≤cap)
    (L : List Bool) (len : L.length=n-k)
    (floor : Nat) (positive : 0<floor) (enough : R.enough floor) :
    R.mean (fun tr => hitAll (capture (old++tr.take k)) L (tr.drop k))
      ≤ ((cap:Rat)/(floor:Rat))^(marks L) := by
  induction k generalizing n old with
  | zero =>
    simp only [List.take_zero,List.append_nil,List.drop_zero,Nat.sub_zero] at len ⊢
    have prob : (0:Rat)≤(cap:Rat)/(floor:Rat) :=
      Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr positive)))
    apply all_marked_probability (capture old) L len floor positive enough _ prob
    rw [Rat.div_def,Rat.div_def]
    apply Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (captureSize old))
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr positive))
  | succ k ih =>
    cases R with
    | finished => omega
    | @draw n A pos nd next =>
      simp only [ForestRun.mean,List.take_succ_cons,List.drop_succ_cons]
      have ap : 0<A.attach.length := by simpa only [List.length_attach] using pos
      have al : forestAverage A.attach (fun a => (next a).mean
          (fun tr => hitAll (capture (old++a.val::tr.take k)) L (tr.drop k)))≤
          forestAverage A.attach (fun _ => ((cap:Rat)/(floor:Rat))^(marks L)) := by
        apply forestAverage_mono
        intro a _
        have eq (tr : List (Fin w)) : old++a.val::tr.take k=(old++[a.val])++tr.take k := by
          simp only [List.append_assoc,List.singleton_append]
        simp only [eq]
        exact ih (by omega) (old++[a.val]) (by omega) (enough.2 a)
      rw [forestAverage_const _ ap] at al
      exact al

end BHPT.SmallCore.DiffuseOwner
