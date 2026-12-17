module
public import BHPT.PathProgramScreen

@[expose] public section
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments FrozenHubCopies
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l χ e : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π τ p : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π) (s : NormalStock n F) (l0 : 1≤l)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Win" => (pathPanel D₀ (prepMask w K N) A.X.bound.radius)
local notation "Charge" => (pathFreshScale c a)

variable (G : ScreenPackage (hostOrder n)
   (pathPanel (2*hubQuota w K (hostOrder n)) (prepMask w K (hostOrder n)) A.X.bound.radius) χ
   (2*hubQuota w K (hostOrder n)) A.X.columnCap (pathFreshScale c a) τ)
   {Z : List (Fin (hostOrder n))} {r : Nat}
   (B : FrozenHubCopies A.X.hub (A.X.actualPinPool Z r))

include s in
theorem screen_fit (i : Fin g) : (A.deck.batch.family i).order≤N :=
  Nat.le_trans (A.guest_sizes s i) (by unfold hostOrder;omega)

noncomputable def screen_old :=
  A.X.maskPinAlarms B A.frame.low s.upper (Nat.succ_pos _) (A.S.uncut_costed l0)
    (A.screen_fit s) G.mesh

theorem screen_old_room :
    ((A.screen_old s l0 G B).map PinSample.Alarm.cost).sum≤1/64 :=
  Rat.le_of_lt (A.X.mask_pin_cost B A.frame.low s.upper (Nat.succ_pos _) (A.S.uncut_costed l0)
    (A.screen_fit s) G.mesh G.screen)

private theorem full_recrop : A.S.D.Recrop A.S.D :=
  ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ D m=>⟨D,m,List.Subset.refl _,List.Subset.refl _⟩⟩

variable (charge : DegreeTerms A.S.D (hostOrder n) (pathFreshScale c a) p)
   {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q) (pair cap : Nat)
local notation "Start" => (A.X.chargedAnchors (B.allocation paid) A.X.bound.radius pair cap)


noncomputable def screen_new
    (run : NativeAnchorRun A.S.sound p Start (Start).cur.todo) : List run.Alarm :=
  run.screenAlarms (Start).cur.todo_balanced A.full_recrop (A.S.uncut_costed l0) A.X.valid.no_hub
    (A.screen_fit s) s.upper (Nat.succ_pos _) charge.lawful charge.rate G.mask

theorem screen_new_room (run : NativeAnchorRun A.S.sound p Start (Start).cur.todo) :
    ((A.screen_new s l0 G B charge paid pair cap run).map Alarm.cost).sum≤1/8 :=
  Rat.le_trans (Rat.le_of_lt (run.screen_alarm_cost (Start).cur.todo_balanced A.full_recrop (A.S.uncut_costed l0)
    A.X.valid.no_hub (A.screen_fit s) s.upper (Nat.succ_pos _) charge.lawful charge.rate
    G.mask G.screen)) (by decide +kernel)

variable (pin : ∀ x∈A.screen_old s l0 G B,x.signal q=false)

include pin in
theorem screen_before (t : List Hop × List (Fin (hostOrder n))) (h : t∈tests N Win) :
    (Start).cur.measuredWeight (A.S.D.tariff t.1) t.2≤
      24*N*(Win*A.X.columnCap)+screenLimit N χ := by
  have fee := row_mass ⟨t,h⟩ (A.S.uncut_costed l0) A.X.valid.no_hub (A.screen_fit s)
  have mask := A.X.screen_skeleton fee t.2
  have old := A.X.old_set (B.allocation paid) fee.none t.2
  have u := A.X.mask_pin_pass B A.frame.low s.upper (Nat.succ_pos _) (A.S.uncut_costed l0)
    (A.screen_fit s) G.mesh paid pin t h
  have b := Nat.le_trans mask (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (small (tested.mp h).2)))
  rw [measuredWeight]
  apply Nat.le_trans _ (Nat.add_le_add b u)
  rw [←old]
  apply Nat.le_of_eq
  apply congrArg Series
  funext i
  rw [measuredRow,show ((Start).cur.A i).1=0 from rfl,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  rfl

include pin in
theorem screen_applied (run : NativeAnchorRun A.S.sound p Start (Start).cur.todo)
    {Y : NativeAnchorState A.S.D N (A.X.oldSlots (B.allocation paid)) (A.X.oldEdges (B.allocation paid))}
    {tr : Trace N} (hit : run.Reaches Y tr)
    (pass : ∀ x∈A.screen_new s l0 G B charge paid pair cap run,x.fail Y tr=false) :
    A.S.D.SmallCapture Win (captureCost N Win χ A.X.columnCap) Y.cur.label :=
  run.screen_alarm_pass (q:=24*N*(Win*A.X.columnCap)+screenLimit N χ)
    (Start).cur.todo_balanced A.full_recrop (A.S.uncut_costed l0) A.X.valid.no_hub (A.screen_fit s) s.upper
    (Nat.succ_pos _) charge.lawful charge.rate G.mask hit pass
    (A.screen_before s l0 G B paid pair cap pin)
end BHPT.AtomPrep.Parity.PathOpening
