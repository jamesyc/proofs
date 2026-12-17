module
public import BHPT.PathChestAcrossRim

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

def width (v : Data b) := v.ρ * (v.p * mass v.I)

theorem wing_point {x : Fin b} {r} (h : x ∈ wing Y v.I u r) : x ∈ v.I :=
  (List.mem_filter.mp h).1

theorem inner_site {x : Fin b} {r} (v : Data b) (h : x ∈ v.I) : (r,x) ∈ sites (domain v) :=
  at_site.mpr (List.mem_append_left _ h)

theorem wing_role (u : Site b) (r : Bool) :
    sector (!r) u ≠ sector r u := by
  cases r
  · exact Ne.symm u.1.next.neq
  · exact u.1.next.neq

theorem wing_size {h : Rat} {r} (a : regularSlice v Y u r h) :
    Near (mass (wing Y v.I u r)) (width v) h := by
  rw [slot_raw]
  have k := a [] (Nat.zero_le _)
    (by simp [Admissible,opposite_side]) (by simp)
  rw [List.length_nil,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at k
  exact k

theorem wing_degree {h : Rat} {r} (a : regularSlice v Y u (!r) h)
    (s : Split v) (hu : u ∈ sites v.O) {x} (hx : x ∈ wing Y v.I u r) :
    Near (exposed v Y u (!r) [(sector r u,x)]) (v.p*width v) h := by
  have diff : u.2 ≠ x := fun e => s.not_inner (at_site.mp hu) (e.symm ▸ wing_point hx)
  have k := a [(sector r u,x)] (by simp)
    (by simp [Admissible,diff,opposite_side,wing_role])
    (fun y hy => (List.mem_singleton.mp hy).symm ▸ inner_site v (wing_point hx))
  rw [show ([(sector r u,x)] : List (Site b)).length = 1 from rfl,
      Rat.pow_succ,show v.p^1 = v.p by rw [Rat.pow_succ,Rat.pow_zero,Rat.one_mul],
      Rat.mul_assoc v.p,scale_permute v.ρ v.p] at k
  exact k

theorem wing_overlap {h : Rat} (a : regularSlice v Y u false h)
    (s : Split v) (hu : u ∈ sites v.O) {x z} (hx : x ∈ wing Y v.I u true)
    (hz : z ∈ wing Y v.I u true) (diff : x ≠ z) :
    Near (Rect.overlap (across v.E u) (wing Y v.I u false) x z : Rat)
      (v.p*v.p*width v) h := by
  rw [across_join]
  have h₁ : u.2 ≠ x := fun e => s.not_inner (at_site.mp hu) (e.symm ▸ wing_point hx)
  have h₂ : u.2 ≠ z := fun e => s.not_inner (at_site.mp hu) (e.symm ▸ wing_point hz)
  have ok : Admissible (sector false u) [u,(u.1.next,x),(u.1.next,z)] := by
    simp [Admissible,h₁,h₂,diff,opposite_side,show sector false u ≠ u.1.next from u.1.next.neq]
  have k := a [(u.1.next,x),(u.1.next,z)] (Nat.le_refl _) ok
    (List.cons_subset.mpr ⟨inner_site v (wing_point hx),
      fun y hy => (List.mem_singleton.mp hy).symm ▸ inner_site v (wing_point hz)⟩)
  have same : v.ρ*(v.p^(2+1)*mass v.I) = v.p*v.p*width v := by
    rw [Rat.pow_succ,show v.p^2 = v.p*v.p by
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul],
      Rat.mul_assoc (v.p*v.p),scale_permute v.ρ (v.p*v.p)]
    rfl
  rw [←same]
  exact k

structure Stats (M : Fin b → Fin b → Bool) (L K : List (Fin b)) (p n e : Rat) : Prop where
  rows : L.Nodup
  cols : K.Nodup
  square : L.length = K.length
  size : Near (mass L) n e
  one : ∀ x ∈ L, Near ((K.countP (M x)) : Rat) (p*n) e
  other : ∀ y ∈ K, Near ((L.countP (fun x => M x y)) : Rat) (p*n) e
  pair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (Rect.overlap M K x y : Rat) ≤ p*p*n + e

theorem Cleared.stats (q : Cleared v D ε Y) (s : Split v) (a : Sweep v Z ε g D)
    (reg : Regular v.E (domain v) v.I v.p d) (core : onCore (sites (domain v)) v.E)
    (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g) (hu : u ∈ sites v.O) :
    Stats (across v.E u) (wing Y v.I u true) (wing Y v.I u false)
      v.p (width v) (debitSize v ε g d) := by
  have z := q.slice s a reg rate g0 hu
  have simple := (List.nodup_append.mp s.simple).1
  refine ⟨simple.filter _,simple.filter _,q.equal s core hu,wing_size (z true),?_,?_,?_⟩
  · intro x hx
    rw [across_raw]
    exact wing_degree (r:=true) (z false) s hu hx
  · intro y hy
    rw [across_raw']
    exact wing_degree (r:=false) (z true) s hu hy
  · intro x hx w hw h
    exact (wing_overlap (z false) s hu hx hw h).up

end BHPT.PathCase.Engine.Clear
