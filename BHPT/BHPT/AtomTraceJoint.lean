module
public import BHPT.AtomTraceLaw

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble
variable {v : Nat}

def tracePair (F : List (WeightedTrace v)) (j k : Nat) (y z : Fin v) : Rat :=
  traceMean F (fun s => atPos j y s*atPos k z s)

/-- Real parent-child joint after one step follows from the earlier
parent marginal, without declaring any sibling or histogram
independence. -/
theorem trace_child_joint (F : List (WeightedTrace v)) (J : EdgeLaw v) (v0 : 0<v)
    (p : Rat) (j : Nat) (upper : ∀ x y,J.forward x y≤p)
    (fallback : ∀ y,J.swap.onHost y≤p) (x z : Fin v) :
    tracePair (reveal (freeStep (childTrial J v0 p j upper fallback)) F) (j+1) 0 x z=
      traceMarginal F j x*J.forward x z := by
  let K := childTrial J v0 p j upper fallback
  unfold tracePair
  rw [trace_bind]
  have per (s : WeightedTrace v) :
      ((List.finRange v).map (fun y => K.mass s.1 y*(atPos (j+1) x (y::s.1)*atPos 0 z (y::s.1)))).sum=
        atPos j x s.1*J.forward x z := by
    have e : (fun y => K.mass s.1 y*(atPos (j+1) x (y::s.1)*atPos 0 z (y::s.1)))=
        fun y => atPos j x s.1*(K.mass s.1 y*indicator (decide (y=z))) := by
      funext y
      change K.mass s.1 y*(atPos j x s.1*indicator (decide (some y=some z)))=_
      simp only [Option.some.injEq]
      grind
    rw [e,rat_sum_map_scale,observe_single_site]
    cases h : s.1[j]? with
    | none =>
      have e : atPos j x s.1=0 := by simp [atPos,h,indicator]
      rw [e,Rat.zero_mul,Rat.zero_mul]
    | some y =>
      by_cases e : y=x
      · subst y
        have r : K.mass s.1 z=J.forward x z := by simp only [K,childTrial,h]
        rw [r]
      · have r : atPos j x s.1=0 := by simp [atPos,h,e,indicator]
        rw [r,Rat.zero_mul,Rat.zero_mul]
  have eq : (fun s : WeightedTrace v => s.2*((List.finRange v).map
    (fun y => K.mass s.1 y*(atPos (j+1) x (y::s.1)*atPos 0 z (y::s.1)))).sum)=
      (fun s => J.forward x z*(s.2*atPos j x s.1)) := by
    funext s
    rw [per]
    grind
  change (F.map (fun s : WeightedTrace v => s.2*((List.finRange v).map
      (fun y => K.mass s.1 y*(atPos (j+1) x (y::s.1)*atPos 0 z (y::s.1)))).sum)).sum=_
  rw [eq,rat_sum_map_scale]
  exact Rat.mul_comm ..

theorem trace_child_marginal (F : List (WeightedTrace v)) (J : EdgeLaw v) (v0 : 0<v)
    (p : Rat) (j : Nat) (upper : ∀ x y,J.forward x y≤p)
    (fallback : ∀ y,J.swap.onHost y≤p) (z : Fin v)
    (present : ∀ s∈F,j<s.1.length) :
    traceMarginal (reveal (freeStep (childTrial J v0 p j upper fallback)) F) 0 z=
      ((List.finRange v).map (fun x => traceMarginal F j x*J.forward x z)).sum := by
  rw [trace_new_marginal]
  let K := childTrial J v0 p j upper fallback
  have per (s : WeightedTrace v) (hs : s∈F) :
      K.mass s.1 z=((List.finRange v).map (fun x => atPos j x s.1*J.forward x z)).sum := by
    let y := s.1[j]'(present s hs)
    have e : s.1[j]?=some y := List.getElem?_eq_some_iff.mpr ⟨present s hs,rfl⟩
    have swap : (fun x => atPos j x s.1*J.forward x z)=
        fun x => J.forward x z*indicator (decide (x=y)) := by
      funext x
      simp only [atPos,e,Option.some.injEq]
      rw [Rat.mul_comm]
      congr 2
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (eq_comm (a := y) (b := x))
    rw [swap,observe_single_site]
    simp only [K,childTrial,e]
  have f (s : WeightedTrace v) (hs : s∈F) : s.2*K.mass s.1 z=
      ((List.finRange v).map (fun x => J.forward x z*(s.2*atPos j x s.1))).sum := by
    have h (x : Fin v) : J.forward x z*(s.2*atPos j x s.1)=s.2*(atPos j x s.1*J.forward x z) := by grind
    rw [List.map_congr_left (fun x _ => h x),rat_sum_map_scale,per s hs]
  change (F.map (fun s : WeightedTrace v => s.2*K.mass s.1 z)).sum=_
  rw [List.map_congr_left f,rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [rat_sum_map_scale]
  exact Rat.mul_comm ..

theorem actual_edge_from_ideal_parent (F : List (WeightedTrace v)) (J : EdgeLaw v) (v0 : 0<v)
    (p : Rat) (j : Nat) (upper : ∀ x y,J.forward x y≤p)
    (fallback : ∀ y,J.swap.onHost y≤p) (x z : Fin v)
    (parent : ∀ y,traceMarginal F j y=J.onHost y) (present : ∀ s∈F,j<s.1.length) :
    let next := reveal (freeStep (childTrial J v0 p j upper fallback)) F
    tracePair next (j+1) 0 x z=J.joint (x,z)/((v:Rat)*(v:Rat)) ∧
      traceMarginal next 0 z=J.swap.onHost z := by
  constructor
  · rw [trace_child_joint,parent,forward_pair_probability]
  · rw [trace_child_marginal F J v0 p j upper fallback z present]
    rw [List.map_congr_left (fun x _ => congrArg (· * J.forward x z) (parent x))]
    exact forward_child_probability J z

end BHPT.AtomPrep
