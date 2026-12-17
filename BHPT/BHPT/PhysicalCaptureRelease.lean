module
public import BHPT.PhysicalCaptureRun
public import BHPT.PhysicalCapturePins

@[expose] public section

/-! Control the preassigned skeleton, then recover the exact start
and release the joint mask bound on the retained original labels. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState PinMerge PinColor Coins Nibble SmallMenu

variable {v k e g K w Q m : Nat} {F : Family g} {U D : AtomDecomposition F K}
    {L : Fin g→Nat} (X : U.Scaffold v)

private theorem by_selected {α : Type} [DecidableEq α] (L J : List α) (nd : L.Nodup)
    (f : α→Nat) (le : ∀ i,f i≤m) (skip : ∀ i,i∉J→f i=0) :
    (L.map f).sum≤m*J.length := by
  have sel : (L.map f).sum=((L.filter fun i => decide (i∈J)).map f).sum := by
    clear nd
    induction L with
    | nil => rfl
    | cons i L ih =>
      by_cases h : i∈J
      · simp only [List.filter_cons,decide_eq_true_eq,h,ite_true,List.map_cons,List.sum_cons,ih]
      simp only [List.filter_cons,decide_eq_true_eq,h,ite_false,List.map_cons,List.sum_cons,ih,
        skip i h,Nat.zero_add]
  rw [sel]
  apply Nat.le_trans (DegreeLedger.sum_map_le _ _ (fun _=>m) (fun i _=>le i))
  rw [DegreeLedger.sum_map_const]
  exact Nat.mul_le_mul_left _ (List.Nodup.length_le_of_subset (List.Pairwise.filter _ nd)
    fun i h=>of_decide_eq_true (List.mem_filter.mp h).2)

theorem screen_skeleton {a : ChargeRow F} (fee : U.Modest a m) (Y : List (Fin v)) :
    X.oldPaid a Y≤m*(Y.length*X.columnCap) := by
  let s (i : Fin g) := ((U i).nonhubIDs.map (onSet a X.label Y i)).sum
  have eq : X.oldPaid a Y=Series s := U.gathered _ (onSet a X.label Y)
  rw [eq,Orientation.series_map]
  apply Nat.le_trans _ (Nat.mul_le_mul_left m (flatMap_length_bound Y X.occupiedBy X.columnCap
    (fun y _=>X.occupied_at y)))
  apply by_selected _ _ (List.nodup_finRange _) s
  · intro i
    apply Nat.le_trans _ ((Modest.on_set fee X.label Y).row i)
    have bound : (U i).nonhubIDs⊆(U i).anchors := fun _ h=>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mp h).1)
    exact Tariff.nodup_le (List.Pairwise.filter _ (List.nodup_append.mp ((X.valid i).old_nodup _)).1)
      bound _
  · intro i h
    have ok (x : Fin (F i).order) (mem : x∈(U i).nonhubIDs) :
        onSet a X.label Y i x=0 := by
      have no : X.label i x∉Y := fun t=>h (List.mem_flatMap.mpr ⟨_,t,
        List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (List.mem_map.mpr
          ⟨x,(List.mem_filter.mp mem).1,rfl⟩)⟩⟩)
      exact ite_eq_right no
    unfold s
    rw [List.map_congr_left ok,DegreeLedger.sum_map_const,Nat.zero_mul]

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState PinMerge PinColor Coins Nibble SmallMenu AtomDecomposition
variable {v k e g K w l Q pair load c : Nat} {F : Family g}
    (S : Stage F K w l v) (C : S.Crops) (X : S.uncut.Scaffold v)
    {Z : List (Fin v)} {r : Nat} (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    (low : ∀ h∈X.hub,v≤Q*h.pins) (few : g≤2*v) (v0 : 0<v)
    {L : Fin g→Nat} (cost : S.uncut.Costed w v L) (fit : ∀ i,(F i).order≤v)
    (mesh : 4*k*Q≤blockSize v e)
    {q : List (List B.Copy)} (paid : PinSample.Joint B.stock q)
    (pin : ∀ a∈X.maskPinAlarms B low few v0 cost fit mesh,a.signal q=false)

include pin in
theorem screen_initial {pair load : Nat} (t : List Hop × List (Fin v)) (h : t∈tests v k) :
    (S.freshStart C X (B.allocation paid) pair load).cur.measuredWeight (S.uncut.tariff t.1) t.2≤
      24*v*(k*X.columnCap)+screenLimit v e := by
  have fee := row_mass ⟨t,h⟩ cost X.valid.no_hub fit
  have s := X.screen_skeleton fee t.2
  have old := X.old_set (B.allocation paid) fee.none t.2
  have u := X.mask_pin_pass B low few v0 cost fit mesh paid pin t h
  have b := Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (small (tested.mp h).2)))
  rw [measuredWeight]
  apply Nat.le_trans _ (Nat.add_le_add b u)
  rw [←old]
  apply Nat.le_of_eq
  apply congrArg Series
  funext i
  rw [measuredRow,S.fresh_empty,AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  rfl

def captureCost (v k e m : Nat) := 24*v*(k*m)+screenLimit v e+screenLimit v e

set_option maxHeartbeats 2000000 in
include pin in
theorem screen_release {pair load c : Nat} {p : Rat} (p0 : 0≤p) (rate : (v:Rat)*p≤(c:Rat)) (mask : 4*2^e*k*c≤v)
    (run : NativeAnchorRun (S.sound C) p (S.freshStart C X (B.allocation paid) pair load) ((S.freshStart C X (B.allocation paid) pair load)).cur.todo)
    (dom : (S.result C).Recrop S.uncut)
    (bal : ((S.freshStart C X (B.allocation paid) pair load)).cur.todoBalance ((S.freshStart C X (B.allocation paid) pair load)).cur.todo)
    {Y : NativeAnchorState (S.result C) v (X.oldSlots (B.allocation paid))
      (X.oldEdges (B.allocation paid))} {tr : Trace v} (hit : run.Reaches Y tr)
    (second : ∀ a∈run.screenAlarms bal dom cost X.valid.no_hub fit few v0 p0 rate mask,
      a.fail Y tr=false) :
    S.uncut.SmallCapture k (captureCost v k e X.columnCap) Y.cur.label := by
  exact run.screen_alarm_pass (q:=24*v*(k*X.columnCap)+screenLimit v e) bal dom cost X.valid.no_hub fit few v0 p0 rate mask hit second
    (S.screen_initial C X B low few v0 cost fit mesh paid pin (pair:=pair) (load:=load))


theorem capture_scaled (v k e m : Nat) (h : Screen v k e) (c : k*m≤blockSize v e) :
    captureCost v k e m*2^e≤312*v*v := by
  have a : 7≤blockSize v e := by
    apply (Nat.le_div_iff_mul_le (show 0<2^e from Nat.pow_pos (by decide))).mpr
    exact Nat.le_trans (Nat.mul_le_mul (by decide : 7≤14)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) h.room
  have b : screenBase v e+screenBits v e≤3*blockSize v e := by
    unfold screenBase screenBits;omega
  have j := Nat.mul_le_mul_left (24*v) c
  have p := Nat.mul_le_mul_left (48*v) b
  have bill : captureCost v k e m≤312*v*blockSize v e := by
    unfold captureCost screenLimit
    rw [Nat.mul_assoc 24,Nat.mul_assoc 24] at j
    rw [Nat.mul_assoc 48,Nat.mul_assoc 48,Nat.mul_left_comm v 3] at p
    rw [Nat.mul_assoc 24,Nat.mul_assoc 48,Nat.mul_assoc 312]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ bill)
  rw [Nat.mul_assoc (312*v)]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

end BHPT.AtomPrep.Decomp.Stage
