module
public import BHPT.PhysicalOrderedOutcome

@[expose] public section

/-! Two simultaneous exponential menus: each short tariff as registered
on the original family, each relevant set of endpoint labels. We use
the same unit, budget and tail length on both adaptive tapes. -/
namespace BHPT.AtomPrep.SmallMenu
open FamilyAnchorState PinMerge Coins Nibble AtomDecomposition
variable {v k e g K : Nat} {F : Family g} {D U : AtomDecomposition F K}

def blockSize (v e : Nat) := v/2^e
def screenBits (v e : Nat) := blockSize v e+6
def screenBase (v e : Nat) := blockSize v e+1
def screenLimit (v e : Nat) := 48*v*(screenBase v e+screenBits v e)
def screenStep (v : Nat) : Rat := ((48*v:Nat):Rat)⁻¹
def screenFee (v e : Nat) : Rat := 1/(2:Rat)^screenBits v e
abbrev Ticket (v k : Nat) := {t//t∈tests v k}

structure Screen (v k e : Nat) : Prop where
  density : 5≤e
  width : k≤v/2^(2*e)
  room : 14*2^(2*e)≤v

theorem Screen.fee (m : Screen v k e) :
    (((tests v k).attach.length:Rat)*screenFee v e)<1/64 := by
  have b := Rat.natCast_lt_natCast.mpr (paid v k e m.density m.width m.room)
  rw [List.length_attach,screenFee]
  have bp : 0<(2:Rat)^screenBits v e := Rat.pow_pos (by decide)
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt bp)
  rw [Rat.mul_assoc _,Rat.div_mul_cancel (Rat.ne_of_gt bp),Rat.mul_one]
  have q : (2:Rat)^screenBits v e=(2:Rat)^blockSize v e*64 := by
    simp only [screenBits,Nat.add_succ,Nat.add_zero,Rat.pow_succ]
    grind only
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at b
  change (((tests v k).length:Nat):Rat)<(2:Rat)^blockSize v e at b
  rw [q]
  grind only

theorem screen_step (pos : 0<v) :
    0≤screenStep v ∧ ((48*v:Nat):Rat)*screenStep v=1 ∧
    ∀ x≤24*v,(x:Rat)*screenStep v≤1/2 := by
  have a := Rat.natCast_pos.mpr (Nat.mul_pos (by decide : 0<48) pos)
  have aa := Rat.le_of_lt (Rat.inv_pos.mpr a)
  have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt a)
  refine ⟨aa,b,fun x m=>?_⟩
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m) aa
  change ((48*v:Nat):Rat)*screenStep v=1 at b
  change (x:Rat)*screenStep v≤((24*v:Nat):Rat)*screenStep v at h
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at b h
  grind only

theorem screen_total (few : g≤2*v) :
    g*(24*v)≤(48*v*2^e)*screenBase v e := by
  have z := Nat.lt_mul_div_succ v (show 0<2^e by exact Nat.pow_pos (by decide))
  apply Nat.le_trans (Nat.mul_le_mul_right _ few)
  rw [show 2*v*(24*v)=48*v*v by
    rw [←Nat.mul_assoc, Nat.mul_right_comm 2 v 24],
    Nat.mul_assoc (48*v) (2^e)]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt z)

theorem screen_fall {p : Rat} {C : Nat} (pos : 0<v) (rate : (v:Rat)*p≤(C:Rat))
    (mask : 4*2^e*k*C≤v) {Y : List (Fin v)} (h : Y.length≤k) :
    ((48*v*2^e:Nat):Rat)*(2*screenStep v*((Y.length:Rat)*p))≤1/2 := by
  have sc := (screen_step pos).2.1
  have z := Rat.natCast_le_natCast.mpr (Nat.le_trans
    (Nat.mul_le_mul_right C (Nat.mul_le_mul_left (4*2^e) h)) mask)
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at z
  have w := Rat.mul_le_mul_of_nonneg_left rate
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤4)
      (Rat.natCast_nonneg (a:=2^e))) (Rat.natCast_nonneg (a:=Y.length)))
  have u := Rat.le_trans w z
  have core : 4*((2^e:Nat):Rat)*(Y.length:Rat)*p≤1 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr pos)
    grind only
  rw [Rat.natCast_mul,show ((48*v:Nat):Rat)*((2^e:Nat):Rat)*(2*screenStep v*((Y.length:Rat)*p))=
     ((48*v:Nat):Rat)*screenStep v*(2*((2^e:Nat):Rat)*(Y.length:Rat)*p) by grind only,sc]
  grind only

theorem row_mass (t : Ticket v k) {w : Nat} {L : Fin g→Nat}
    (cost : U.Costed w v L) (nh : U.NoHubPredecessor) (fit : ∀ i,(F i).order≤v) :
    U.Modest (U.tariff t.val.1) (24*v) :=
  modest_short cost nh fit _ (tested.mp t.property).1

theorem scheduled_width (W : List (Fin g)) (dom : D.Recrop U)
    {b : SourceWeight F} (fee : U.Modest b (24*v)) :
    ∀ x∈scheduledWeights D b W,x≤24*v := by
  induction W with
  | nil => simp [scheduledWeights]
  | cons i W ih =>
    intro x hx
    rw [scheduledWeights] at hx
    rcases List.mem_cons.mp hx with rfl|m
    · split
      · apply fee.point
        rw [←dom.anchors i,AnchorTopology.anchors]
        exact List.mem_append_right _ (List.getElem_mem _)
      · exact Nat.zero_le _
    exact ih x m

theorem screen_rare {u : Rat} (bound : (2:Rat)^screenBits v e*u≤1) : u≤screenFee v e := by
  have p : 0<(2:Rat)^screenBits v e := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ p
  rw [screenFee,Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.mul_comm]
  exact bound

end BHPT.AtomPrep.SmallMenu
