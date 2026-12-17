module
public import BHPT.PathChestOrbit

@[expose] public section

/-! Four exact classes of row, including the completely unused
inner-inner class. -/
namespace BHPT.PathCase.Engine.Round
open Linear Vacancy
variable {b : Nat} {v : Data b} {k l : Rat} {P : Pages b} {Q : Volume b}
  {IO OI : Sheets b} {x y z : Fin b}

def sheet (s : Split v) (a : Fractional v k l IO OI P Q) : Book b where
  M := v.I ++ v.O
  simple := s.simple
  pay := payment v.I P Q
  positive := by
    intro d hd
    rcases full_value s a hd with h|⟨_,h⟩
    · rw [h];exact Rat.le_refl
    · exact h.nonneg

theorem sheet_live (s : Split v) (a : Fractional v k l IO OI P Q)
    {d : Trio b} (h : d ∈ (sheet s a).offered) :
    boundary v.E .x d.1 d.2.1 d.2.2 = true ∧
      ¬(d.1 ∈ v.I ∧ d.2.1 ∈ v.I ∨ d.2.1 ∈ v.I ∧ d.2.2 ∈ v.I ∨
        d.2.2 ∈ v.I ∧ d.1 ∈ v.I) := by
  have hd := ((sheet s a).offer_iff d).mp h
  have pos : 0 < payment v.I P Q d := hd.2
  constructor
  · rcases full_value s a hd.1 with h0|⟨_,hr⟩
    · rw [h0] at pos;exact False.elim (Rat.lt_irrefl pos)
    by_cases q : boundary v.E .x d.1 d.2.1 d.2.2
    · exact q
    rw [hr.absent q] at pos;exact False.elim (Rat.lt_irrefl pos)
  · intro m
    have h0 : payment v.I P Q d = 0 := by
      unfold payment orbit
      grind
    rw [h0] at pos
    exact Rat.lt_irrefl pos

theorem sheet_size (s : Split v) (a : Fractional v k l IO OI P Q)
    {H : Rat} (c : k+l ≤ H) (p : 0 ≤ H) (i : Fin (sheet s a).bids) :
    mass (sheet s a).M*(sheet s a).price i ≤ 2*H := by
  have z := (sheet s a).price_pos i
  have d := ((sheet s a).offer_iff _).mp ((sheet s a).live i)
  change 0 < payment v.I P Q ((sheet s a).proposal i) at z
  rcases full_value s a d.1 with h|⟨r,h⟩
  · rw [h] at z;exact False.elim (Rat.lt_irrefl z)
  have small := Rat.mul_le_mul_of_nonneg_right s.double (Rat.le_of_lt z)
  apply Rat.le_trans small
  rw [Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
  by_cases t : boundary v.E .x ((sheet s a).proposal i).1
      ((sheet s a).proposal i).2.1 ((sheet s a).proposal i).2.2
  · exact Rat.le_trans (h.inside t).2 c
  · rw [h.absent t,Rat.mul_zero]
    exact p

def load (v : Data b) (P : Pages b) (Q : Volume b) : Sheets b :=
  fun c x y => total (v.I ++ v.O) (fun z => payment v.I P Q (rotate c x y z))

theorem load_sum (v : Data b) (P : Pages b) (Q : Volume b) (c : Role) (x y : Fin b) :
    load v P Q c x y =
      total v.I (fun z => orbit v.I P Q c x y z) +
      total v.O (fun z => orbit v.I P Q c x y z) := by
  simp only [load,total,List.map_append,List.sum_append,payment_rotate]

theorem full_oo (s : Split v) (a : Fractional v k l IO OI P Q)
    (c : Role) (hx : x ∈ v.O) (hy : y ∈ v.O) :
    load v P Q c x y = sideValue v.E c x y := by
  rw [load_sum,←a.target.oo c x hx y hy,fibreOO,Rat.add_comm]
  congr 1
  · apply total_eq
    intro z hz
    simp [orbit,s.not_inner hx,s.not_inner hy,s.not_inner hz]
  · apply total_eq
    intro z hz
    simp [orbit,s.not_inner hx,s.not_inner hy,hz]

theorem full_io (s : Split v) (a : Fractional v k l IO OI P Q)
    (c : Role) (hx : x ∈ v.I) (hy : y ∈ v.O) :
    load v P Q c x y = sideValue v.E c x y - IO c x y := by
  rw [load_sum,total_zero (S:=v.I) (f:=fun z => orbit v.I P Q c x y z)
    (fun z hz => by simp [orbit,hx,hz]),Rat.zero_add]
  refine Eq.trans ?_ (a.target.io c x hx y hy)
  apply total_eq
  intro z hz
  simp [orbit,hx,s.not_inner hy,s.not_inner hz]

theorem full_oi (s : Split v) (a : Fractional v k l IO OI P Q)
    (c : Role) (hx : x ∈ v.O) (hy : y ∈ v.I) :
    load v P Q c x y = sideValue v.E c x y - OI c x y := by
  rw [load_sum,total_zero (S:=v.I) (f:=fun z => orbit v.I P Q c x y z)
    (fun z hz => by simp [orbit,s.not_inner hx,hy,hz]),Rat.zero_add]
  have e := a.target.oi c.next y hy x hx
  rw [takeIn,c.next_prev] at e
  rw [←e]
  apply total_eq
  intro z hz
  simp [orbit,s.not_inner hx,hy,s.not_inner hz]

theorem full_ii (hx : x ∈ v.I) (hy : y ∈ v.I) (c : Role) : load v P Q c x y = 0 :=
  total_zero (fun z _ => invalid_payment _ hx hy z P Q c)

end BHPT.PathCase.Engine.Round
