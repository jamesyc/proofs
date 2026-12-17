module
public import BHPT.PathChestImage

@[expose] public section

/-! Correction is added to the initial assignment and thereby
changes the exact projections, not merely the vertex totals. -/

namespace BHPT.PathCase.Engine
open Linear
variable {b : Nat} {I O : List (Fin b)} {U P : Pages b}
  {W Q : Volume b} {H F B : Sheets b}

def combineInner (U P : Pages b) : Pages b :=
  fun c z x y => U c z x y + P c z x y

def combineOuter (W Q : Volume b) : Volume b :=
  fun x y z => W x y z + Q x y z

theorem spin_combine (W Q : Volume b) (c : Role) (x y z : Fin b) :
    spin (combineOuter W Q) c x y z = spin W c x y z + spin Q c x y z := by
  cases c <;> rfl

theorem fibreOO_combine (I O : List (Fin b)) (U P : Pages b) (W Q : Volume b)
    (c : Role) (x y : Fin b) :
    fibreOO I O (combineInner U P) (combineOuter W Q) c x y =
      fibreOO I O U W c x y + fibreOO I O P Q c x y := by
  have h : spin (combineOuter W Q) c x y =
      fun z => spin W c x y z + spin Q c x y z := by
    funext z;exact spin_combine _ _ _ _ _ _
  rw [fibreOO,h,add_total]
  unfold combineInner fibreOO;rw [add_total];grind

theorem Projection.restore
    (p : Projection I O (diff H (fibreOO I O U W))
      (diff F (fibreIO O U)) (diff B (fibreOI O U)) P Q) :
    Projection I O H F B (combineInner U P) (combineOuter W Q) := by
  constructor
  · intro c x hx y hy
    rw [fibreOO_combine,p.oo c x hx y hy,diff];grind
  · intro c z hz x hx
    have a := p.io c z hz x hx
    unfold diff fibreIO at a
    unfold fibreIO combineInner
    rw [add_total,a];grind
  · intro c z hz y hy
    have a := p.oi c z hz y hy
    unfold diff fibreOI at a
    unfold fibreOI combineInner
    rw [add_total,a];grind

namespace Vacancy
variable {v : Data b} {e : Rat} {IO OI : Sheets b}

def takeOut (v : Data b) (IO : Sheets b) : Sheets b :=
  fun c z x => sideValue v.E c z x - IO c z x

def takeIn (v : Data b) (OI : Sheets b) : Sheets b :=
  fun c z y => sideValue v.E c.prev y z - OI c.prev y z

theorem Corrected.conservation (p : Corrected v e IO OI)
    (bal : FullBalance v.E v.I v.O) :
    Conserved v.I v.O (sideValue v.E) (takeOut v IO) (takeIn v OI) := by
  constructor
  · intro c z hz
    have a := bal c z
    have h := p.inner c z hz
    unfold takeOut takeIn;rw [sub_total,sub_total]
    unfold degreeOut degreeIn at a h; grind
  · intro c x hx
    have a := bal c x
    have h := p.exterior c x hx
    unfold takeOut takeIn
    rw [sub_total,sub_total,c.next_prev]
    unfold degreeOut degreeIn at a;grind

end Vacancy
end BHPT.PathCase.Engine
