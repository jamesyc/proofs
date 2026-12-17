module
public import BHPT.PathProgramWideRails
public import BHPT.PathProgramScreenApplied

@[expose] public section

/-! The wide [.both] source loss is paid on the actual original labels
by two old/fresh pre-enrolled alarms. The broad mask may be selected
after seeing the run; all such masks were included before either draw. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l χ : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ τ u εb : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "r" => A.X.bound.radius
local notation "Charge" => (pathFreshScale c a)
local notation "Qw" => (priorVarianceCap c)
local notation "Qp" => (pathSamplerCost c)
variable {L pair : Nat}
local notation "Cap" => (thinLoad N L)
local notation "Size" => (longMenu N L)
local notation "Chart" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "prob" => (2*Chart^4/(N:Rat))

variable (M : BulkSelection (A.offer c0 B T))
local notation "Offer" => (A.offer c0 B T)
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
local notation "Fee" => (A.native_wide_fee s l0)
variable (d1 : δ≤1) (e1 : A.Z.loss≤1)
    (read : ∀ y∈A.priorWideTariffColumns s l0 c0 B T,y.Read
      (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω M.σ δ A.Z.loss)
    (S₀ : A.WideRails L χ a τ)
local notation "Wt" => (A.S.D.tariff [Hop.both])
variable {q : List (List (M.namedStock (show (A.offer c0 B T).mask=
    A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).Copy)}
    (paid : PinSample.Joint (M.namedStock (show (A.offer c0 B T).mask=
       A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).stock q)
    (terms : DegreeTerms A.S.D (hostOrder n) (pathFreshScale c a)
      (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat)))
local notation "Start" => (A.X.chargedAnchors ((Bank).allocation paid) r pair Cap)
local notation "State" => (NativeAnchorState A.S.D N (A.X.oldSlots ((Bank).allocation paid)) (A.X.oldEdges ((Bank).allocation paid)))
local notation "Old" => (A.nativeWideOld s c0 B T prices l0 M d1 e1 read S₀)

private theorem native_wide_recrop : A.S.D.Recrop A.S.D :=
  ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ D m=>⟨D,m,List.Subset.refl _,List.Subset.refl _⟩⟩

variable (run : NativeAnchorRun A.S.sound
    (2*(2+(PColorTargets.anchorFloor G)⁻¹)^4/(hostOrder n:Rat))
    (A.X.chargedAnchors ((M.namedStock (show (A.offer c0 B T).mask=
       A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).allocation paid)
       A.X.bound.radius pair (thinLoad (hostOrder n) L))
    (A.X.chargedAnchors ((M.namedStock (show (A.offer c0 B T).mask=
       A.X.actualPinPool A.J.pin.exceptional A.X.bound.radius from rfl)).allocation paid)
       A.X.bound.radius pair (thinLoad (hostOrder n) L)).cur.todo)

noncomputable def nativeWideNew :=
  run.screenAlarms (Start).cur.todo_balanced A.native_wide_recrop (A.S.uncut_costed l0)
    A.X.valid.no_hub (A.screen_fit s) s.upper (Nat.succ_pos _) terms.lawful terms.rate S₀.mask

theorem native_wide_new_room :
    ((A.nativeWideNew s c0 B T l0 M S₀ paid terms run).map Alarm.cost).sum≤1/64 :=
  Rat.le_of_lt (run.screen_alarm_cost (Start).cur.todo_balanced A.native_wide_recrop (A.S.uncut_costed l0)
    A.X.valid.no_hub (A.screen_fit s) s.upper (Nat.succ_pos _) terms.lawful terms.rate S₀.mask S₀.screen)

set_option maxHeartbeats 3300000 in
theorem native_wide_applied {Y : State} {tr : Trace N} (hit : run.Reaches Y tr)
    (pin : ∀ x∈Old,x.signal q=false)
    (pass : ∀ x∈A.nativeWideNew s c0 B T l0 M S₀ paid terms run,x.fail Y tr=false) :
    ∀ J : List (Fin N),J.length≤Size→A.S.D.mass (onSet Wt Y.cur.label J)≤wideCost N Size χ := by
  intro J len
  let P := (List.finRange N).filter (fun x=>decide (x∈J))
  have hp : P∈hosts N Size := include_filter _ (Nat.le_trans
    (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) (fun _ m=>
      of_decide_eq_true (List.mem_filter.mp m).2)) len)
  have t : ([Hop.both],P)∈tests N Size := tested.mpr ⟨by decide,hp⟩
  have measure := pass _ (List.mem_map.mpr ⟨⟨_,t⟩,List.mem_attach _ _,rfl⟩)
  have w : Y.cur.measuredWeight Wt P <
      (Start).cur.measuredWeight Wt P+screenLimit N χ := Nat.lt_of_not_ge (of_decide_eq_false measure)
  have old := A.X.wide_old A.frame.helmet P
  have skel := Nat.le_trans old (Nat.mul_le_mul_right _ (small hp))
  have pi := A.X.wide_pin_pass (Bank) (Nat.succ_pos _) Fee
    (A.native_wide_drift s l0 c0 B T prices M d1 e1 read) S₀.mesh paid pin ([Hop.both],P) t
  have pre : (Start).cur.measuredWeight Wt P≤Size*(2329*N)+screenLimit N χ := by
    apply Nat.le_trans _ (Nat.add_le_add skel pi)
    rw [measuredWeight,←A.X.old_set ((Bank).allocation paid) (show A.S.D.offHubs Wt from (Fee).none) P]
    apply Nat.le_of_eq
    apply congrArg Series
    funext i
    rw [measuredRow,show ((Start).cur.A i).1=0 from rfl,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
    rfl
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_of_lt w) (Nat.add_le_add_right pre _))
  apply Nat.le_of_eq
  unfold mass measuredWeight
  apply congrArg Series
  funext i
  rw [measuredRow,Y.cur.full_placed (hit.length_done run).2]
  simp only [P,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  rfl
end BHPT.AtomPrep.Parity.PathOpening
