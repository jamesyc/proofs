module
public import BHPT.AtomReveal
public import BHPT.InfluenceCauchy

@[expose] public section

namespace BHPT.AtomPrep

open Binary Coins Nibble TerminalMoments
variable {v : Nat}

def traceMean (F : List (WeightedTrace v)) (f : Trace v→Rat) : Rat :=
  (F.map (fun s => s.2*f s.1)).sum

def freeStep (K : RevealStep v p) : FiniteDemand v p := ⟨K,none⟩

theorem trace_bind (F : List (WeightedTrace v)) (K : RevealStep v p) (f : Trace v→Rat) :
    traceMean (reveal (freeStep K) F) f=
      (F.map (fun s => s.2*((List.finRange v).map (fun y => K.mass s.1 y*f (y::s.1))).sum)).sum := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    have one : traceMean (nextTraces (freeStep K) s) f=
        s.2*((List.finRange v).map (fun y => K.mass s.1 y*f (y::s.1))).sum := by
      unfold traceMean nextTraces freeStep agrees
      simp only [ite_true,List.map_map,Function.comp_def]
      rw [←rat_sum_map_scale]
      apply congrArg List.sum
      apply List.map_congr_left
      intro y _
      exact Rat.mul_assoc ..
    unfold traceMean reveal at *
    rw [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,one,ih]

theorem trace_free_old (F : List (WeightedTrace v)) (K : RevealStep v p) (f : Trace v→Rat) :
    traceMean (reveal (freeStep K) F) (fun s => f s.tail)=traceMean F f := by
  rw [trace_bind]
  unfold traceMean
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  have t : (fun y => K.mass s.1 y*f (y::s.1).tail)=(fun y => f s.1*K.mass s.1 y) := by
    funext y
    exact Rat.mul_comm ..
  rw [t,rat_sum_map_scale,K.total,Rat.mul_one]

theorem total_trace_is_mean (F : List (WeightedTrace v)) :
    totalTraceMass F=traceMean F (fun _ => 1) := by
  unfold totalTraceMass traceMean
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact (Rat.mul_one s.2).symm

theorem trace_free_normalized (F : List (WeightedTrace v)) (K : RevealStep v p) :
    totalTraceMass (reveal (freeStep K) F)=totalTraceMass F := by
  rw [total_trace_is_mean,total_trace_is_mean]
  exact trace_free_old F K (fun _ => 1)

def atPos (j : Nat) (y : Fin v) (s : Trace v) : Rat :=
  indicator (decide (s[j]?=some y))

def traceMarginal (F : List (WeightedTrace v)) (j : Nat) (y : Fin v) : Rat :=
  traceMean F (atPos j y)

theorem trace_old_marginal (F : List (WeightedTrace v)) (K : RevealStep v p) (j : Nat) (y : Fin v) :
    traceMarginal (reveal (freeStep K) F) (j+1) y=traceMarginal F j y := by
  have eq : ∀ s∈reveal (freeStep K) F,atPos (j+1) y s.1=atPos j y s.1.tail := by
    intro s h
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    rfl
  unfold traceMarginal
  rw [←trace_free_old F K (atPos j y)]
  unfold traceMean
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  rw [eq _ hs]

theorem host_marginal_cap (J : EdgeLaw v) (p : Rat) (y : Fin v) (cap : J.first y≤p*(v:Rat)) :
    J.onHost y≤p := by
  have n := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  apply Rat.le_of_mul_le_mul_right _ n
  rw [EdgeLaw.onHost,Rat.div_mul_cancel (Rat.ne_of_gt n)]
  exact cap

def firstTrial (J : EdgeLaw v) (v0 : 0<v) (p : Rat)
    (upper : ∀ y,J.onHost y≤p) : RevealStep v p where
  mass _ := J.onHost
  nonneg _ y := Rat.mul_nonneg (Rat.le_of_lt (J.first_pos y))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  total _ := marginal_normalized J v0
  cap _ := upper

/-- Native previous-position lookup. The fallback is a real normalized
law and is never used in a legal parent-child event. -/
def childTrial (J : EdgeLaw v) (v0 : 0<v) (p : Rat) (j : Nat)
    (upper : ∀ x y,J.forward x y≤p) (fallback : ∀ y,J.swap.onHost y≤p) : RevealStep v p where
  mass s y := match s[j]? with
    | some x => J.forward x y
    | none => J.swap.onHost y
  nonneg s y := by
    cases s[j]? with
    | some x => exact forward_nonneg J x y
    | none => exact (firstTrial J.swap v0 p fallback).nonneg s y
  total s := by
    cases s[j]? with
    | some x => exact forward_normalized J x
    | none => exact marginal_normalized J.swap v0
  cap s y := by
    cases s[j]? with
    | some x => exact upper x y
    | none => exact fallback y

theorem observe_single_site (f : Fin v→Rat) (z : Fin v) :
    ((List.finRange v).map (fun y => f y*indicator (decide (y=z)))).sum=f z := by
  have e : (fun y => f y*indicator (decide (y=z)))=(fun y => if decide (y=z) then f y else 0) := by
    funext y
    by_cases e : y=z <;> simp [e,indicator,Rat.mul_one,Rat.mul_zero]
  rw [e,←sum_filter_as_ite]
  have h : ((List.finRange v).filter (fun y => decide (y=z))).Perm [z] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr (fun _ => by simp)
  rw [rat_sum_perm h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

theorem trace_new_marginal (F : List (WeightedTrace v)) (K : RevealStep v p) (z : Fin v) :
    traceMarginal (reveal (freeStep K) F) 0 z=(F.map (fun s => s.2*K.mass s.1 z)).sum := by
  unfold traceMarginal
  rw [trace_bind]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  change s.2*((List.finRange v).map (fun y => K.mass s.1 y*indicator (decide (some y=some z)))).sum=_
  simp only [Option.some.injEq,observe_single_site]

theorem root_trace_marginal (F : List (WeightedTrace v)) (J : EdgeLaw v) (v0 : 0<v) (p : Rat)
    (upper : ∀ y,J.onHost y≤p) (norm : totalTraceMass F=1) (z : Fin v) :
    traceMarginal (reveal (freeStep (firstTrial J v0 p upper)) F) 0 z=J.onHost z := by
  rw [trace_new_marginal]
  have e : (fun (s : WeightedTrace v) => s.2*(firstTrial J v0 p upper).mass s.1 z)=
      fun s => J.onHost z*s.2 := by funext s; exact Rat.mul_comm ..
  rw [e,rat_sum_map_scale]
  change J.onHost z*totalTraceMass F=_
  rw [norm,Rat.mul_one]

end BHPT.AtomPrep
