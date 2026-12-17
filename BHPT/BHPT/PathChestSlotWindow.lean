module
public import BHPT.PathChestSlotAnchors

@[expose] public section

/-! A common guest census for slot capacity and physical pressure.
Y counts two-free masks, Z counts endpoint/other-free masks. The
error is multiplied by the number of eligible guests, never by the
number of possible jobs of all guests. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


structure GuestScale where
  jobs : Rat
  Y : Rat
  Z : Rat
  jobErr : Rat
  hitErr : Rat
  maskErr : Rat
  endErr : Rat
  jobs0 : 0≤jobs
  jobErr0 : 0≤jobErr
  hitErr0 : 0≤hitErr

def GuestScale.cost (q : GuestScale) := q.jobs+q.jobErr
def GuestScale.touches (q : GuestScale) (d : Rat) := 2*d*q.cost+q.hitErr
def GuestScale.window (q : GuestScale) : RawWindow where
  anchors := q.Z + q.Z
  eligible := q.jobs*q.Y
  anchorErr := q.endErr+q.endErr
  eligibleErr := (q.Y+q.maskErr)*q.jobErr+q.jobs*q.maskErr
  hitsErr := (q.Y+q.maskErr)*(q.hitErr+q.hitErr)

structure QuasiCells (d : Rat) (q : GuestScale) : Prop where
  jobs : ∀ s,jobsAt E s≠[] → Near ((jobsAt E s).length:Rat) q.jobs q.jobErr
  hits : ∀ s,jobsAt E s≠[] → ∀ x,E.free s x=true →
    Near (guestHits E s x) (2*d*((jobsAt E s).length:Rat)) q.hitErr
  masks : ∀ e∈G.edges,Near ((pairGuests E e).length:Rat) q.Y q.maskErr
  ends : ∀ x y,G.Adj x y → Near ((anchorGuests E x y).length:Rat) q.Z q.endErr

theorem dense_near {α : Type} (L : List α) (f : α→Rat) {a e x : Rat}
    (each : ∀ s∈L,Near (f s) a e)
    (hi : (L.length:Rat)≤x) (e0 : 0≤e) :
    Near (L.map f).sum (a*L.length) (x*e) := by
  have p := rat_sum_map_le L f (fun _ => a+e) (fun s m => (each s m).up)
  have r := rat_sum_map_le L (fun _ => a-e) f (by
    intro s m
    have := (each s m).down
    grind only)
  have k := Rat.mul_le_mul_of_nonneg_right hi e0
  rw [rat_sum_const] at p r
  constructor <;> grind only

variable {d : Rat} {q : GuestScale}

theorem inventory_from_cells (H : QuasiCells E d q) (d0 : 0≤d) :
    SlotInventory E q.cost (q.touches d) := by
  have p := q.jobs0
  have r := q.jobErr0
  have sz (s) : ((jobsAt E s).length:Rat)≤q.cost := by
    by_cases empty : jobsAt E s=[]
    · simp only [empty,List.length_nil,Rat.natCast_ofNat,GuestScale.cost]; grind only
    · exact (H.jobs s empty).up
  refine ⟨sz,?_⟩
  intro s x f
  have cost : 0≤q.cost := by unfold GuestScale.cost; grind only
  have two : 0≤2*d := by grind only
  by_cases empty : jobsAt E s=[]
  · have touch := Rat.mul_nonneg two cost
    have a := q.hitErr0
    simp only [guestHits,empty,List.map_nil,List.sum_nil,GuestScale.touches]
    grind only
  · have touch := Rat.mul_le_mul_of_nonneg_left (sz s) two
    have a := (H.hits s empty x f).up
    unfold GuestScale.touches
    grind only

end BHPT.PathCase.StageG
