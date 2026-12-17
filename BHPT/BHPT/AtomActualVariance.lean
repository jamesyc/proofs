module
public import BHPT.AtomAdaptiveRun

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat} {p : Rat}

private theorem square0 (w : Rat) : 0≤w*w := by
  by_cases h : 0≤w
  · exact Rat.mul_nonneg h h
  · have n : 0≤-w := by grind
    have q := Rat.mul_nonneg n n
    grind

def revealAverage (A : RevealStep v p) (h : Trace v) (f : Fin v→Rat) : Rat :=
  anchorSum (fun x => A.mass h x*f x)

theorem reveal_average_scale (A : RevealStep v p) (h : Trace v) (f : Fin v→Rat) (b : Rat) :
    revealAverage A h (fun x => b*f x)=b*revealAverage A h f := by
  unfold revealAverage anchorSum
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  grind

theorem reveal_average_add (A : RevealStep v p) (h : Trace v) (f g : Fin v→Rat) :
    revealAverage A h (fun x => f x+g x)=revealAverage A h f+revealAverage A h g := by
  unfold revealAverage anchorSum
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  grind

theorem reveal_average_sub (A : RevealStep v p) (h : Trace v) (f g : Fin v→Rat) :
    revealAverage A h (fun x => f x-g x)=revealAverage A h f-revealAverage A h g := by
  unfold revealAverage anchorSum
  rw [←rat_sum_map_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  grind

theorem reveal_average_const (A : RevealStep v p) (h : Trace v) (b : Rat) :
    revealAverage A h (fun _ => b)=b := by
  unfold revealAverage anchorSum
  have eq : (fun x => A.mass h x*b)=(fun x => b*A.mass h x) := funext (fun _ => Rat.mul_comm _ _)
  rw [eq,rat_sum_map_scale,A.total h,Rat.mul_one]

theorem reveal_average_mono (A : RevealStep v p) (h : Trace v) (f g : Fin v→Rat)
    (le : ∀ x,f x≤g x) : revealAverage A h f≤revealAverage A h g :=
  rat_sum_map_le _ _ _ (fun x _ => Rat.mul_le_mul_of_nonneg_left (le x) (A.nonneg h x))

theorem reveal_center_exact (A : RevealStep v p) (h : Trace v) (f : Fin v→Rat) :
    revealAverage A h (fun x => f x-revealAverage A h f)=0 := by
  rw [reveal_average_sub,reveal_average_const,Rat.sub_self]

theorem reveal_variance_exact (A : RevealStep v p) (h : Trace v) (f : Fin v→Rat) :
    let μ := revealAverage A h f
    revealAverage A h (fun x => (f x-μ)*(f x-μ))=revealAverage A h (fun x => f x*f x)-μ*μ := by
  let μ := revealAverage A h f
  change revealAverage A h (fun x => (f x-μ)*(f x-μ))=_
  have eq : (fun x => (f x-μ)*(f x-μ))=fun x => (f x*f x-(2*μ)*f x)+μ*μ :=
    funext (fun _ => by grind)
  rw [eq,reveal_average_add,reveal_average_sub,reveal_average_scale,reveal_average_const]
  change _-(2*μ)*μ+μ*μ=_-μ*μ
  grind

/-- Conditional variance of the real bounded signed score. No jump
count is inflated by the number of descendants: its cost is its
conditional absolute majorant. -/
theorem reveal_variance_by_mass (A : RevealStep v p) (h : Trace v) (f u : Fin v→Rat)
    (M : Rat) (_M0 : 0≤M) (bound : ∀ x,Box (f x) (u x)) (majorant : ∀ x,u x≤M) :
    let μ := revealAverage A h f
    revealAverage A h (fun x => (f x-μ)*(f x-μ))≤M*revealAverage A h u := by
  dsimp only
  rw [reveal_variance_exact]
  have b := reveal_average_mono A h (fun x => f x*f x) (fun x => M*u x) (fun x => by
    have h := bound x
    have u0 : 0≤u x := by have l := h.1; have t := h.2; grind
    have q := h.mul h
    have k := Rat.mul_le_mul_of_nonneg_right (majorant x) u0
    rw [Rat.mul_comm M (u x)] at k
    exact Rat.le_trans q.2 (by rwa [Rat.mul_comm (u x) M] at k))
  rw [reveal_average_scale] at b
  have μ2 := square0 (revealAverage A h f)
  grind

def givenHostWeight (y : Fin v) (w : Rat) (x : Fin v) : Rat := if x=y then w else 0

theorem given_host_expectation (A : RevealStep v p) (h : Trace v) (y : Fin v) (w : Rat) :
    revealAverage A h (givenHostWeight y w)=A.mass h y*w := by
  unfold revealAverage anchorSum
  have eq : (fun x => A.mass h x*givenHostWeight y w x) =
      fun x => if decide (x=y) then A.mass h x*w else 0 := by
    funext x
    by_cases h : x=y <;> simp [givenHostWeight,h,Rat.mul_zero]
  rw [eq,←sum_filter_as_ite]
  have p : ((List.finRange v).filter fun x => decide (x=y)).Perm [y] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
      (fun x => by simp)
  rw [rat_sum_perm p]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

theorem given_host_variance_exact (A : RevealStep v p) (h : Trace v) (y : Fin v) (w : Rat) :
    let μ := A.mass h y*w
    revealAverage A h (fun x => (givenHostWeight y w x-μ)*(givenHostWeight y w x-μ))=
      A.mass h y*(1-A.mass h y)*(w*w) := by
  let f := givenHostWeight y w
  have μ := given_host_expectation A h y w
  have e : (fun x => f x*f x)=givenHostWeight y (w*w) := by
    funext x
    unfold f givenHostWeight
    by_cases h : x=y <;> simp [h]
  have v := reveal_variance_exact A h f
  change revealAverage A h (fun x => (f x-revealAverage A h f)*(f x-revealAverage A h f))=
    revealAverage A h (fun x => f x*f x)-revealAverage A h f*revealAverage A h f at v
  rw [show revealAverage A h f=A.mass h y*w from μ,e,
    given_host_expectation A h y (w*w)] at v
  grind

/-- The new-anchor point majorant yields the sharpened rare-hit
variance charged to the actual grouped mass at a fixed host. -/
theorem given_host_variance_cap (A : RevealStep v p) (h : Trace v) (y : Fin v) (w : Rat) :
    let μ := A.mass h y*w
    revealAverage A h (fun x => (givenHostWeight y w x-μ)*(givenHostWeight y w x-μ))≤p*(w*w) := by
  dsimp only
  rw [given_host_variance_exact]
  have t := A.nonneg h y
  have w2 := square0 w
  have q := Rat.mul_nonneg t t
  have r := Rat.mul_nonneg q w2
  have s := Rat.mul_le_mul_of_nonneg_right (A.cap h y) w2
  grind

end BHPT.AtomPrep
