module
public import BHPT.DirectForecast

@[expose] public section

/-! At the live predecessor draw the numerator is the same posted
one-variable row, extended by the target. This handles *both* direct
parents of a predecessor; that is why the length-three screen is used. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r pair cap b d : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C η : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g}

def directLoss (v d : Nat) (C η : Rat) : Rat :=
  η*C+2*((d:Rat)*C^4)*C/(v:Rat)+η

theorem direct_loss_nonneg (v d : Nat) (c0 : 0≤C) (e0 : 0≤η) (v0 : 0<v) :
    0≤directLoss v d C η := by
  unfold directLoss
  exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg e0 c0)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide)
      (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg c0))) c0)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))))) e0

private theorem unit_quotient {x y : Rat} (m : 0<y) (h : Box (x-y) (η*y)) :
    Box (x/y-1) η := by
  have lo := h.1
  have hi := h.2
  have cancel := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt m)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ m <;> grind

theorem direct_observation {T : AnchorTags v g}
    (bound : T.Bounded C) (sym : ∀ y z,T.direct y z=T.direct z y)
    (Y : Trace v) (two : Y.length≤2) (allowed : Fin v→Bool) (few : anchorReject allowed≤d)
    (room : rowLoss v d C η≤(v:Rat)/2) (z : Fin v)
    (den : Box (anchorSum (T.raw i Y)-(v:Rat)) (η*(v:Rat)))
    (num : Box (anchorSum (T.raw i (Y++[z]))-(v:Rat)) (η*(v:Rat))) :
    Box (anchorObserve (T.raw i Y) allowed (fun y=>T.direct y z)-1)
      (directLoss v d C η) := by
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have vr := Rat.natCast_pos.mpr v0
  have da := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
      (Rat.pow_nonneg (n:=4) c0)
  have ready := Rat.le_trans (rat_add_le (Rat.le_refl (a:=η*(v:Rat))) da) room
  have tight (y) : Box (T.direct y z) C := by
    have h := bound.direct y z
    exact ⟨by grind,h.2⟩
  have obs := anchor_observe_full_error (T.raw i Y) allowed (fun y=>T.direct y z)
    v0 (C^4) η C (T.raw_interval bound i Y two) tight den ready
  have e : (fun y=>T.raw i Y y*T.direct y z)=T.raw i (Y++[z]) := by
    funext y
    rw [AnchorTags.raw_add_direct,sym y z]
  rw [e] at obs
  have cost := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left da
      (by decide : (0:Rat)≤2)) c0) (Rat.le_of_lt (Rat.inv_pos.mpr vr))
  have q := obs.add (unit_quotient vr num)
  simp only [Rat.div_def] at q
  unfold directLoss
  simp only [Rat.div_def]
  unfold Box at *
  constructor <;> grind

variable (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)

/-- These are the short fixed-query row tests, not a menu over final
adaptive labelings. -/
def ThreeRows (r : Nat) (η : Rat) : Prop :=
  ∀ j (Y : Trace v),Y.length≤3→FixedQueryGood H.geometry r j Y→
    Box (anchorSum (((aux P).tags H.status H.tape).raw j Y)-(v:Rat)) (η*(v:Rat))

theorem direct_parent_drift (path : H.Rails r pair cap b d i)
    (state : A.ShortReady H.bank.roster H.reach pair cap b)
    (sound : D.Sound) {hk} (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags H.status H.tape)
    (bound : ((aux P).tags H.status H.tape).Bounded C)
    (full : ThreeRows H P r η) (room : rowLoss v d C η≤(v:Rat)/2)
    (z : Fin v) (on : watching H r z i ((A.cur.A i).2.directLabels hk)=true) :
    Box (rowMean row (fun y=>((aux P).tags H.status H.tape).direct y z)-1)
      (directLoss v d C η) := by
  obtain ⟨far,paid⟩ := path.support sound state hk
  have two := BulkBoard.two i A sound hk
  have far' := watch_extends H far on
  rw [row_mean_is_native_observation,same]
  exact direct_observation bound ((aux P).direct_symmetric H.status H.tape)
    _ two _ paid room z (full i _ (by omega) far)
      (full i _ (by rw [List.length_append,List.length_singleton];omega) far')

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
