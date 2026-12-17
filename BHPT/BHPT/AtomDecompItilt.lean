module
public import BHPT.AtomDecompIbias

@[expose] public section

/-! Physical path compensation from genuine normalized counts, without
a free path-mass parameter or a postulated zero-bias equality. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase PTilt

variable {g n K w l c j u : Nat} {F : Family g} {B : (i : Fin g)→BarePacking (F i)}

structure Volume (C : Plans B) (n : Nat) where
  unpinned : Nat
  positive : 0<hostBudget n
  remains : 0<unpinned
  room : 2*(debit C+tipsDue C)≤unpinned

noncomputable def Deck.volume (L : Deck B c n j u) {C : Plans L.source}
    (s : NormalStock n F) (stock : hostBudget n≤162*c*bareStock F B)
    (small : 32768*c*j≤hostOrder n) {bad} {J : Groups g}
    (use : L.Use bad J) (counts : L.Quotas J C)
    (S : Program L.batch K w l (hostOrder n)) (high : 2≤baseCut w K (hostOrder n)) :
    Volume C n where
  unpinned := hostBudget n-S.D.pinMass
  positive := Nat.mul_pos s.positive (Nat.succ_pos _)
  remains := by
    have e := S.margin s B high stock
    have m : 0<hostBudget n := Nat.mul_pos s.positive (Nat.succ_pos _)
    apply Classical.byContradiction
    intro h
    rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero] at e
    omega
  room := L.normal_room s stock small use counts S high

namespace Volume
variable {C : Plans B} (V : Volume C n)
    (J : EdgeLaw (hostOrder n)) (A : ParentLaws C (hostOrder n))

def ordinary := V.unpinned-(debit C+tipsDue C)

theorem half : V.unpinned≤2*V.ordinary := by
  have := V.room
  unfold ordinary
  omega

def fraction (a : Nat) : Rat := (a:Rat)/(hostBudget n:Rat)

def input : Input (hostOrder n) where
  positive := Nat.succ_pos _
  normal := fraction (n:=n) V.ordinary
  pathMass := fraction (n:=n) (debit C)
  endMass := fraction (n:=n) (tipsDue C)
  LMass := fraction (n:=n) ((tipList C).filter A.secondary).length
  normal_pos := Rat.mul_pos (Rat.natCast_pos.mpr (by have := V.half; have := V.remains; omega))
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr V.positive))
  LMass_nonneg := Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr V.positive)))
  spine := symmJoint J
  symm := symmJoint_symm J
  normalized := symmJoint_normal J (Nat.succ_pos _)
  endpointBias x := A.delta (tipList C) x/(2*(hostBudget n:Rat))
  bias_zero := by
    rw [avg_div,A.delta_avg (Nat.succ_pos _)]
    grind

theorem mass_eq :
    (V.input J A).normal+(V.input J A).pathMass+(V.input J A).endMass =
      fraction (n:=n) V.unpinned := by
  have h : V.ordinary+debit C+tipsDue C=V.unpinned := by
    have := V.room
    unfold ordinary
    omega
  have eq := congrArg (fun a : Nat => (a:Rat)) h
  simp only [Rat.natCast_add] at eq
  change fraction (n:=n) V.ordinary+fraction (n:=n) (debit C)+fraction (n:=n) (tipsDue C)=_
  simp only [fraction,Rat.div_def,←Rat.add_mul,eq]

theorem small_L : (V.input J A).LMass≤(V.input J A).endMass :=
  Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (Nat.le_trans (List.length_filter_le _ _)
      (Nat.le_of_eq (tip_count C))))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr V.positive)))

theorem normal_half : fraction (n:=n) V.unpinned≤2*(V.input J A).normal := by
  have h := Rat.natCast_le_natCast.mpr V.half
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have e := Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr V.positive)))
  rw [Rat.mul_assoc 2] at e
  exact e

theorem endpoint_total (x y : Fin (hostOrder n)) :
    let R := V.input J A
    ((tipList C).map (fun t => A.uniformEdge R.shift t x y)).sum/(hostBudget n:Rat) =
      R.endMass+R.endpointBias x+R.endpointBias y+R.LMass*(R.shift x+R.shift y) := by
  let R := V.input J A
  dsimp only
  rw [A.uniform_sum,tip_count]
  change _ = fraction (n:=n) (tipsDue C) +
    A.delta (tipList C) x/(2*(hostBudget n:Rat)) +
    A.delta (tipList C) y/(2*(hostBudget n:Rat)) +
    fraction (n:=n) ((tipList C).filter A.secondary).length*(R.shift x+R.shift y)
  simp only [fraction,Rat.div_def,Rat.inv_mul_rev]
  grind

/-- The m standard edges contribute the modified symmetrization;
all designated edges contribute their *actual* parent scores. -/
theorem physical (x y : Fin (hostOrder n)) :
    let R := V.input J A
    R.normal*(symmJoint J x y+R.tilt x y)+
      ((tipList C).map (fun t => A.uniformEdge R.shift t x y)).sum/(hostBudget n:Rat) =
    fraction (n:=n) V.unpinned*symmJoint J x y-fraction (n:=n) (debit C) := by
  have e := (V.input J A).physical_conservation x y
  rw [V.mass_eq] at e
  dsimp only
  rw [V.endpoint_total]
  simp only [Rat.add_assoc] at e ⊢
  exact e

end Volume

namespace Program
variable {W : Batch F} (S : Program W K w l (hostOrder n))
    {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K (hostOrder n)) (ok : ∀ i,(S.plans i).Allowed (C i))

noncomputable def parentOf (z : (S.trim C high ok).body.Cell) : (S.trim C high ok).body.Cell := by
  classical
  exact if s : ∃ t,S.locator C high ok t=z then S.parent_cell C high ok (Classical.choose s)
    else z

theorem parent_at (t : Tip C) :
    S.parentOf C high ok (S.locator C high ok t)=S.parent_cell C high ok t := by
  have h : ∃ u,S.locator C high ok u=S.locator C high ok t := ⟨_,rfl⟩
  rw [parentOf,dite_eq_left h,S.locator_injective C high ok (Classical.choose_spec h)]

variable (J : (S.trim C high ok).body.Cell→EdgeLaw (hostOrder n))
    (secondary : (S.trim C high ok).body.Cell→Bool)

noncomputable def term (k : Fin (hostOrder n)→Rat)
    (z : (S.trim C high ok).body.Cell) (x : Fin (hostOrder n)) : Rat :=
  let p := S.parentOf C high ok z
  (if secondary p then (J p).second else (J p).first) x +
    if secondary p then 2*k x else 0

/-- P1 as a sum over the actual marked free entries in the template
file. Orientation of a parent can be any fixed input bit. -/
theorem paid_column (V : Volume C n) (common : EdgeLaw (hostOrder n))
    (x y : Fin (hostOrder n)) :
    let R := V.input common (S.atParents C high ok J secondary)
    let L := (S.cells C high ok).filter (S.flagged C high ok)
    let f := S.term C high ok J secondary R.shift
    R.normal*(symmJoint common x y+R.tilt x y)+
      (L.map (fun z => (f z x+f z y)/2)).sum/(hostBudget n:Rat) =
      Volume.fraction (n:=n) V.unpinned*symmJoint common x y-Volume.fraction (n:=n) (debit C) := by
  dsimp only
  rw [S.cell_sum]
  simp only [term,S.parent_at]
  have e := V.physical common (S.atParents C high ok J secondary) x y
  dsimp only [ParentLaws.uniformEdge,ParentLaws.shifted,ParentLaws.profile,atParents] at e
  exact e

end Program
end BHPT.AtomPrep.Parity
