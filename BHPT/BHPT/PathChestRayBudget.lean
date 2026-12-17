module
public import BHPT.PathChestPriceWedge

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

variable {s : Cascade.Scale} {Z : ArcStock b}

theorem receipt_visible (e : Exposure v a (levelFee s.k s.t))
    (nd : (bill D).Nodup) (part : (v.I++v.O).Perm (List.finRange b))
    (removed : (Z++v.E).Perm E) (charge : a*mass (v.I++labels Z) ≤ 4*b)
    (val : Valid E) (reg : Regular E (List.finRange b) (List.finRange b) v.p h)
    (mixed : GuestOrder E C v.p δ h) (fee : 0 ≤ h) (height : a*h ≤ 1)
    (unit : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) (rate : a*s.η ≤ 1)
    (thick : 1 ≤ u*(v.p*v.p)) (u0 : 0 ≤ u)
    (r : Receipt s v D (menu C v.O)) (g : Option (Fin j)) (c : Role) (x : Fin b) :
    Small (24*u*b) (a*((visible C v.O g c x D:Rat)-target v.p δ g c*b)) := by
  obtain ⟨sp,IO,OI,U,W,d,counts⟩ := r
  have hit := counts _ (present_ray C v.O g c x)
  rw [visible_read nd,Cascade.Scale.billSize,mass,part.length_eq,List.length_finRange] at hit
  have m := wedge_forecast val reg mixed fee ⟨Rat.le_of_lt e.pay,e.unit⟩ unit g c x
  have up := booking_error sp d.density e part C g c x
  have a0 : 0 ≤ a := by have := e.base;grind only
  have down := board_error part removed a0 charge C g c x
  exact release (Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt))
    ⟨Rat.le_of_lt e.pay,e.unit⟩ thick u0 a0 rate height hit up down m

theorem finish_ray {X Y m n r w : Rat} (a0 : 0 ≤ a) (fee : a*h ≤ 1)
    (X0 : 0 ≤ X) (u1 : 1 ≤ u)
    (main : Small (24*u*X) (a*(m-Y))) (all : Small (24*u*X) (a*(n-p*X)))
    (endpoints : Small (h*X) (r-p*X)) (lower : m ≤ w) (upper : w+n ≤ m+r) :
    Small (50*u*X) (a*(w-Y)) := by
  have hi := lt_scale upper a0
  have lo := lt_scale lower a0
  have mh := main.hi
  have ml := main.lo
  have nl := all.lo
  have rh := (endpoints.scale a0).hi
  have rhs := rt fee X0
  have nx := rt u1 X0
  constructor <;> grind only

theorem receipt_all (frame : C.Frame A) (hD : C.Cycles A (L++K))
    (reg : Regular (full C A) (List.finRange b) (List.finRange b) p h)
    (a0 : 0 ≤ a) (fee : a*h ≤ 1) (u1 : 1 ≤ u) (c : Role) (x : Fin b)
    (e : ∀ i : Option (Fin j), Small (24*u*b)
      (a*((visible C O i c x (L.map Cascade.triple):Rat) - target p δ i c*b))) :
    Small (50*u*b)
      (a*((marked C g c x ((L++K).map Cascade.triple):Rat) - target p δ g c*b)) := by
  have n := e none
  rw [show target p δ (none : Option (Fin j)) c = p by simp [target,chance]] at n
  have r := observed_degree frame hD reg c x
  rw [List.map_append] at r ⊢
  obtain ⟨lo,hi⟩ := visible_interval C O g c x (L.map Cascade.triple) (K.map Cascade.triple)
  have bound := Rat.natCast_le_natCast.mpr hi
  rw [Rat.natCast_add,Rat.natCast_add] at bound
  exact finish_ray a0 fee Rat.natCast_nonneg u1 (e g) n r
    (Rat.natCast_le_natCast.mpr lo) bound


end BHPT.PathCase.Engine.Measure
