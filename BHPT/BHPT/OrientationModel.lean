module
public import BHPT.BinaryCounts

@[expose] public section

/-! Deterministic exact outdegree repair by unused directed two-paths. -/
namespace BHPT.Orientation

open Binary

variable {v : Nat}
abbrev Arc (v : Nat) := Fin v × Fin v

def out (A : List (Arc v)) (x : Fin v) : Nat := load A Prod.fst x
def entering (A : List (Arc v)) (x : Fin v) : Nat := load A Prod.snd x

def attached (x : Fin v) (e : Arc v) : Bool := decide (e.1=x ∨ e.2=x)
def incident (A : List (Arc v)) (x : Fin v) : Nat := count A (attached x)

def name (e : Arc v) : Arc v := if e.1.val ≤ e.2.val then e else e.swap

@[simp] theorem name_swap (e : Arc v) : name e.swap = name e := by
  rcases e with ⟨x,y⟩
  unfold name
  dsimp
  by_cases h : x.val ≤ y.val
  · by_cases h' : y.val ≤ x.val
    · have eq : x=y := Fin.ext (Nat.le_antisymm h h')
      subst y
      simp
    · simp [h,h']
  · have h' : y.val ≤ x.val := by omega
    simp [h,h']

structure Step (v : Nat) where
  task : Arc v
  mid : Fin v
  deriving DecidableEq

def Step.first (s : Step v) : Arc v := (s.task.1,s.mid)
def Step.second (s : Step v) : Arc v := (s.mid,s.task.2)
def Step.arcs (s : Step v) : List (Arc v) := [s.first,s.second]
def retired (R : List (Step v)) : List (Arc v) := R.flatMap Step.arcs

theorem retired_cons (s : Step v) (R : List (Step v)) :
    retired (s::R) = s.first::s.second::retired R := rfl

theorem name_preserves_loop_freedom {e : Arc v} : (name e).1 ≠ (name e).2 ↔ e.1 ≠ e.2 := by
  unfold name
  split <;> simp [eq_comm]

theorem attached_le (x : Fin v) (e : Arc v) :
    (if attached x e then 1 else 0) ≤ (if e.1=x then 1 else 0)+(if e.2=x then 1 else 0) := by
  unfold attached
  by_cases h : e.1=x <;> by_cases h' : e.2=x <;> simp [h,h']

theorem both_load_eq_incident (A : List (Arc v)) (x : Fin v)
    (loops : ∀ e∈A, e.1≠e.2) : out A x+entering A x=incident A x := by
  induction A with
  | nil => rfl
  | cons e A ih =>
    have el : e.1≠e.2 := loops e (by simp)
    have hi := ih (fun a ha => loops a (by simp [ha]))
    unfold out entering incident at *
    rw [load_cons,load_cons,cons_count]
    have hh : (if attached x e then 1 else 0 : Nat) = if e.1=x ∨ e.2=x then 1 else 0 := by
      simp only [attached,decide_eq_true_eq]
    rw [hh]
    by_cases h : e.1=x <;> by_cases h' : e.2=x
    · exact False.elim (el (h.trans h'.symm))
    · simp [h,h']; omega
    · simp [h,h']; omega
    · simp [h,h',hi]

theorem loads_retired (R : List (Step v)) (x : Fin v) :
    out (retired R) x = out (R.map Step.task) x+load R Step.mid x ∧
    entering (retired R) x = entering (R.map Step.task) x+load R Step.mid x := by
  induction R with
  | nil => exact ⟨rfl,rfl⟩
  | cons s R ih =>
    rw [retired_cons,List.map_cons]
    unfold out entering at *
    simp only [load_cons,Step.first,Step.second]
    exact ⟨by omega,by omega⟩

theorem series_map (f : Fin v → Nat) : Series f = ((List.finRange v).map f).sum := by
  simp [Series,List.finRange,Function.comp_def]

theorem sum_load_range (A : List α) (f : α → Fin v) :
    Series (load A f) = A.length := by
  rw [series_map]
  induction A with
  | nil =>
    change ((List.finRange v).map (fun _ => 0)).sum = 0
    simp [DegreeLedger.sum_map_const]
  | cons a A ih =>
    have eq : load (a::A) f = fun x => (if f a=x then 1 else 0)+load A f x :=
      funext (load_cons A f · a)
    rw [eq,Graph.sum_map_add,ih,List.length_cons]
    have filterEq : (List.finRange v).filter (fun x => decide (f a=x)) = [f a] := by
      have nd := (List.nodup_finRange v).filter (fun x => decide (f a=x))
      have hm : f a∈ (List.finRange v).filter (fun x => decide (f a=x)) := by simp
      have h := List.Nodup.length_le_of_subset nd (l₂ := [f a]) (fun {y} hy => by
        obtain ⟨_,e⟩ := List.mem_filter.mp hy
        simp [of_decide_eq_true e])
      cases hq : (List.finRange v).filter (fun x => decide (f a=x)) with
      | nil => simp [hq] at hm
      | cons b B =>
        have h₀ : (b::B).length ≤ ([f a] : List (Fin v)).length := by simpa only [hq] using h
        simp only [List.length_cons,List.length_nil] at h₀
        have bl : B.length = 0 := by omega
        have bn := List.length_eq_zero_iff.mp bl
        subst B
        simp [hq] at hm
        simp [hm]
    have h := DegreeLedger.count_eq_length_filter (List.finRange v) (fun x => decide (f a=x))
    rw [filterEq] at h
    simp only [DegreeLedger.count,decide_eq_true_eq,List.length_cons,List.length_nil] at h
    omega

/-- The total row demand of an actual orientation equals its exact edge count. -/
theorem sum_out (A : List (Arc v)) : Series (out A) = A.length :=
  sum_load_range A Prod.fst

end BHPT.Orientation
