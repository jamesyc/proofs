module
public import BHPT.AtomBulkFinishFence

@[expose] public section

/-! # Restricted label products

A prescription may fix any subset of positions, including none or
all. Enumerating the remaining labels is an exact reindexing of the
corresponding cylinder, not an extra sampling assertion. The trace
convention is the same reversed order as in the native full table.
-/

namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v : Nat} {p : Rat}

abbrev BulkPattern (v : Nat) := List (Option (Fin v))

namespace BulkPattern

def pins (H : BulkPattern v) : List (Fin v) := H.filterMap id

def holes : BulkPattern v → Nat
  | [] => 0
  | none::H => holes H+1
  | some _::H => holes H

theorem sizes (H : BulkPattern v) : (pins H).length + holes H = H.length := by
  induction H with
  | nil => rfl
  | cons b H ih =>
    cases b <;> simp only [pins,List.filterMap_cons,id_eq,holes,List.length_cons] at ih ⊢ <;> omega

def plug : BulkPattern v → Trace v → Trace v
  | [], _ => []
  | none::_, [] => []
  | none::H, x::X => x::plug H X
  | some y::H, X => y::plug H X

theorem plug_length (H : BulkPattern v) {X : Trace v} (good : X.length=holes H) :
    (plug H X).length=H.length := by
  induction H generalizing X with
  | nil => rfl
  | cons b H ih =>
    cases b with
    | none =>
      cases X with
      | nil => cases good
      | cons x X =>
        rw [plug,List.length_cons,List.length_cons,ih (Nat.succ.inj good)]
    | some y => rw [plug,List.length_cons,List.length_cons,ih good]

/-- A free coordinate of the original word is now either a constant
label or a coordinate of the shorter word of unspecified positions. -/
def bump : Fin v ⊕ Nat → Fin v ⊕ Nat
  | .inl x => .inl x
  | .inr k => .inr (k+1)

def locate : BulkPattern v→Nat→Fin v ⊕ Nat
  | [], _ => .inr 0
  | none::_, 0 => .inr 0
  | some y::_, 0 => .inl y
  | none::H,k+1 => bump (locate H k)
  | some _::H,k+1 => locate H k

def readAt (X : Trace v) : Fin v ⊕ Nat→Option (Fin v)
  | .inl y => some y
  | .inr k => X[k]?

theorem locate_label (H : BulkPattern v) {X : Trace v} (len : X.length=holes H)
    (a : Nat) (i : a<H.length) : (plug H X)[a]?=readAt X (locate H a) := by
  induction H generalizing X a with
  | nil => cases i
  | cons b H ih =>
    cases b with
    | none =>
      cases X with
      | nil => cases len
      | cons x X =>
        cases a with
        | zero => rfl
        | succ a =>
          have e := ih (Nat.succ.inj len) a (Nat.lt_of_succ_lt_succ i)
          rw [plug,List.getElem?_cons_succ,e,locate]
          cases locate H a <;> rfl
    | some y =>
      cases a with
      | zero => rfl
      | succ a => exact ih len a (Nat.lt_of_succ_lt_succ i)

theorem locate_mem (H : BulkPattern v) (a : Nat) (i : a<H.length) :
    match locate H a with
    | .inl y => y∈pins H
    | .inr k => k<holes H := by
  induction H generalizing a with
  | nil => cases i
  | cons b H ih =>
    cases a with
    | zero =>
      cases b with
      | none => exact Nat.zero_lt_succ _
      | some y => exact List.mem_cons_self ..
    | succ a =>
      have r := ih a (Nat.lt_of_succ_lt_succ i)
      cases b with
      | none =>
        rw [locate]
        cases e : locate H a with
        | inl y => rw [e] at r; exact r
        | inr k => rw [e] at r; exact Nat.succ_lt_succ r
      | some y =>
        rw [locate]
        cases e : locate H a with
        | inl z => rw [e] at r; exact List.mem_cons_of_mem _ r
        | inr k => rw [e] at r; exact r

def restrict (t : Trace v→Bool) : BulkPattern v → Trace v → Bool
  | [], X => t X
  | _::_, [] => false
  | b::H, x::X => restrict t H X && agrees x b

def fits (H : BulkPattern v) : Trace v→Bool := restrict (fun _ => true) H

theorem trace_eq (D : List (FiniteDemand v p)) (t : Trace v→Bool) :
    traceConstraint D.reverse t = restrict t (D.map (fun d => d.prescribed)) := by
  induction D with
  | nil => rfl
  | cons A D ih =>
    have e : traceConstraint (A::D).reverse t=prependConstraint A (traceConstraint D.reverse t) := by
      simp only [traceConstraint,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [e,ih,List.map_cons]
    funext X
    cases X <;> rfl

/-- Cylinder integration by exact reindexing. In particular, when
there are no remaining variables the left side has just one term. -/
theorem sum_plug (H : BulkPattern v) (f : Trace v→Rat) :
    ((labelTuples v (holes H)).map (fun X => f (plug H X))).sum =
      ((labelTuples v H.length).map (fun X => f X * indicator (fits H X))).sum := by
  induction H generalizing f with
  | nil =>
    change f []+0=f []*1+0
    rw [Rat.mul_one]
  | cons b H ih =>
    rw [List.length_cons,labelTuples,bulk_sum_flat]
    cases b with
    | none =>
      rw [holes,labelTuples,bulk_sum_flat]
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      simp only [List.map_map,Function.comp_def,plug,fits,restrict,agrees,Bool.and_true]
      exact ih (fun X => f (x::X))
    | some y =>
      rw [holes]
      let g := fun X => f (y::X)
      have lemmaY := ih g
      let h := fun X x => f (x::X)*indicator (fits (some y::H) (x::X))
      have swap := rat_sum_map_swap (List.finRange v) (labelTuples v H.length) (fun x X => h X x)
      simp only [List.map_map,Function.comp_def,plug]
      rw [swap]
      refine Eq.trans lemmaY ?_
      apply congrArg List.sum
      apply List.map_congr_left
      intro X _
      let k := fun x => f (x::X)*indicator (fits H X)
      refine Eq.trans (observe_single_site k y).symm ?_
      apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      by_cases q : x=y
      · subst x
        cases hh : restrict (fun _ => true) H X <;>
          simp [h,k,fits,restrict,agrees,indicator,hh,Rat.mul_one,Rat.mul_zero]
      · simp [h,k,fits,restrict,agrees,indicator,q,Rat.mul_zero]

def annotate : BulkPattern v→List (RevealStep v p)→List (FiniteDemand v p)
  | b::H,s::R => ⟨s,b⟩::annotate H R
  | _,_ => []

theorem annotate_spec (H : BulkPattern v) (R : List (RevealStep v p)) (len : H.length=R.length) :
    ((annotate H R).map fun t => t.step) = R ∧
    ((annotate H R).map fun t => t.prescribed) = H ∧
    prescribedCount (annotate H R).reverse=(pins H).length := by
  induction H generalizing R with
  | nil =>
    cases R with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons => cases len
  | cons b H ih =>
    cases R with
    | nil => cases len
    | cons s R =>
      obtain ⟨h₁,h₂,h₃⟩ := ih R (Nat.succ.inj len)
      refine ⟨by rw [annotate,List.map_cons,h₁],by rw [annotate,List.map_cons,h₂],?_⟩
      unfold prescribedCount count at h₃ ⊢
      simp only [List.filter_reverse,List.length_reverse,pins] at h₃
      cases b <;> simp [annotate,pins,h₃]

theorem ideal_bound (H : BulkPattern v) (R : List (RevealStep v p))
    (len : H.length=R.length) (p0 : 0≤p) :
    ((labelTuples v (holes H)).map fun X => BulkPrior.point R (plug H X)).sum ≤
      p^(pins H).length := by
  rw [sum_plug H (BulkPrior.point R)]
  have h := BulkPrior.cylinder (annotate H R).reverse p0
  obtain ⟨e,f,k⟩ := annotate_spec H R len
  dsimp only at h
  rw [List.map_reverse,List.reverse_reverse,e,trace_eq,f,k] at h
  rw [len]
  exact h

end BulkPattern
end BHPT.AtomPrep
