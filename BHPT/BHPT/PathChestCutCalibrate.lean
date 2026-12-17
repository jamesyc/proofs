module
public import BHPT.PathChestCutDemand

@[expose] public section

/-! The two central-bit levels are determined by actual charge
targets and anchor counts. They are not free normalization inputs. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

section Parameters
variable {H : Graph (hostOrder b)} (Y : EBook I H t)

def anchorTotal (s : Bool) :=
  sideSum Y.side (fun x => (endIncidence x (rosterPairs Y.roster):Int)) s

theorem half_anchors (s : Bool) : (anchorTotal Y s:Rat)=2*anchorMass Y s := by
  change (sideSum Y.side (fun x => (endIncidence x
    ((List.finRange t).map (fun a => (Y.start a,Y.stop a))):Int)) s:Rat) = _
  unfold endIncidence anchorMass
  induction List.finRange t with
  | nil => simp [sideSum,empty_total]
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Int.natCast_add]
    rw [side_add,side_add,side_vertex,side_vertex,Rat.intCast_add,Rat.intCast_add,ih]
    unfold oldSides lastSides
    grind only

def calibrated (D : Bool → Int) (s : Bool) :=
  ((D s:Rat)-anchorMass Y s)/(t:Rat)

theorem calibrated_exact (D : Bool → Int) (positive : 0<t) (s : Bool) :
    expectedQuota Y (calibrated Y D false) (calibrated Y D true) s = (D s:Rat) := by
  have nz : (t:Rat)≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr positive)
  have k : (if s then calibrated Y D true else calibrated Y D false) = calibrated Y D s := by
    cases s <;> rfl
  rw [expectedQuota,k,calibrated,Rat.mul_comm,Rat.div_mul_cancel nz]
  grind only

end Parameters

theorem calibrated_range {δ γ ε : Rat} (positive : 0<t)
    (total : (D.afterGraph P).edges.length=7*t+3*(j*q)+11*n)
    (s : Bool)
    (edge : Near (edgeDiag E.side (D.afterGraph P).edges s:Rat)
      (((D.afterGraph P).edges.length:Rat)/4) δ)
    (anchor : Near (anchorTotal E s:Rat) (t:Rat) γ)
    (long : Near (longDiag J E.side s:Rat) ((n:Rat)/4) ε)
    (slack : δ+γ/2+ε+((j:Rat)*q)/4 ≤ (t:Rat)/50) :
    123/100≤calibrated E (targetDiag D E J) s ∧
      calibrated E (targetDiag D E J) s≤127/100 := by
  have p := Rat.natCast_pos.mpr positive
  have j0 : 0≤(j:Rat)*q := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  rw [total] at edge
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at edge
  rw [half_anchors] at anchor
  obtain ⟨a,b'⟩ := edge
  obtain ⟨c,u⟩ := anchor
  obtain ⟨g,h⟩ := long
  unfold calibrated targetDiag
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,
    Rat.intCast_ofNat]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] <;> grind only

end BHPT.PathCase.StageG
