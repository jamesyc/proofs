module
public import BHPT.AtomRationalGrid

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v : Nat} {p : Rat}

theorem reveal_mass_at_most_one (A : RevealStep v p) (h : Trace v) (y : Fin v) :
    A.mass h y≤1 := by
  have e := one_mem_le_sum (List.finRange v) (A.mass h)
    (fun x _ => A.nonneg h x) (List.mem_finRange y)
  rwa [A.total h] at e

def hostWatch (A : RevealStep v p) (y : Fin v) (w : Trace v→Rat) : RationalWatch v p where
  reveal := A
  score h := givenHostWeight y (w h)

theorem host_watch_centered_range (A : RevealStep v p) (y : Fin v) (w : Trace v→Rat)
    (M : Trace v→Rat) (h : Trace v) (x : Fin v) (b : Box (w h) (M h)) :
    Box ((hostWatch A y w).score h x-revealAverage A h ((hostWatch A y w).score h)) (M h) := by
  change Box (givenHostWeight y (w h) x-revealAverage A h (givenHostWeight y (w h))) (M h)
  rw [given_host_expectation]
  have p0 := A.nonneg h y
  have p1 := reveal_mass_at_most_one A h y
  have sup : Box (A.mass h y) 1 := ⟨by grind,p1⟩
  have low : Box (1-A.mass h y) 1 := ⟨by grind,by grind⟩
  by_cases e : x=y
  · rw [givenHostWeight,ite_eq_left e]
    have q := low.mul b
    simp only [Rat.one_mul] at q
    have t : w h-A.mass h y*w h=(1-A.mass h y)*w h := by grind
    rwa [t]
  · rw [givenHostWeight,ite_eq_right e,show (0:Rat)-A.mass h y*w h=-(A.mass h y*w h) by grind]
    simpa only [Rat.one_mul] using (sup.mul b).neg

/-- Concrete stage for a selected host's grouped earlier-parent
mass. Its variance allowance is the real rare-hit probability
times the square of that grouped charge. It can be stopped after
a failed guard without changing the first hit. -/
def hostWatchStage (A : RevealStep v p) (y : Fin v) (w M : Trace v→Rat) (m k : Nat)
    (k0 : 0<k) (s : Rat) (s0 : 0≤s)
    (grid : ∀ h x,h.length≤m→
      let r := hostWatch A y w
      (cut k (r.score h x-revealAverage A h (r.score h)):Rat)=
        (k:Rat)*(r.score h x-revealAverage A h (r.score h)))
    (amplitude : ∀ h,h.length≤m→Box (w h) (M h))
    (step : ∀ h,h.length≤m→M h*s≤1/2) :
    AnchorStage v p (s/(k:Rat)) := by
  let r := hostWatch A y w
  let V (h : Trace v) := A.mass h y*(1-A.mass h y)*(w h*w h)
  have v0 (h : Trace v) (_ : h.length≤m) : 0≤V h := by
    have l := A.nonneg h y
    have u := reveal_mass_at_most_one A h y
    have w₂ : 0≤w h*w h := by
      by_cases e : 0≤w h
      · exact Rat.mul_nonneg e e
      · have t : 0≤-w h := by grind
        have r := Rat.mul_nonneg t t
        grind
    exact Rat.mul_nonneg (Rat.mul_nonneg l (by grind)) w₂
  refine rationalWatchStage r m k k0 s s0 M V grid
    (fun h x ht => host_watch_centered_range A y w M h x (amplitude h ht)) step v0 ?_
  intro h _
  let f := givenHostWeight y (w h)
  have mean : revealAverage A h f=A.mass h y*w h := given_host_expectation A h y (w h)
  change revealAverage A h (fun x => (f x-revealAverage A h f)*(f x-revealAverage A h f))≤V h
  rw [mean,given_host_variance_exact]
  exact Rat.le_refl

end BHPT.AtomPrep
