module
public import BHPT.SmallCoreExceptionalLightLoss
public import BHPT.SmallCoreExceptionalLightSingleTape
public import BHPT.SmallCoreExceptionalLightPairScales
public import BHPT.SmallCoreSelectedLightJump
public import BHPT.SmallCoreSelectedLightQueries

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.SelectedInputFamily
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light HeavyDateRoster
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (V : Z.SelectedInputFamily A)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "Q" => A.U
local notation "W" => Z.restLabels
local notation "I" => V.lightIds Z A
variable (paint : (i : Fin A.U.length)→Fin (Z.exceptionalFamily (A.U.get i)).order→Fin 3)
local notation "J" => jobs Z (V.roster Z A paint) (cells Z A)

set_option maxHeartbeats 3000000 in
/-- Assemble the whole actual light run with all independent test
families on a single draw. At completion the same installed maps
satisfy both host load estimates and both directions of overlap. -/
theorem finish_actual_light
    (pairs : HeavyPairBook K (Fin N))
    (valid : List (Fin K)→Z.LightWorld (t:=K)→Prop)
    (offer : ∀ i L (S : Z.LightWorld (t:=K)),valid (i::L) S→¬S.alert Z Q (10200*K)→
      ∃ wBan,∃ C : HeavyDatedJob.LightChoice Z (J i) S.history Q W [] wBan,
        ∀ B : C.Payment,valid L (S.advance Z J i B))
    (S : Z.LightWorld (t:=K)) (ready : valid I S)
    (r : Nat) (r0 : 0<r) (order : r^100≤K) (hi : K<(r+1)^100)
    (big : ((10:Nat)^55)^100≤K)
    (μH μL : Nat) (fair : V.Fair Z A (fun i=> !V.heavy i) paint μL 27)
    (sumLo : 10000*K≤μH+μL) (sumHi : μH+μL≤10009*K)
    (heavyLo : ∀ x∈Q,(μH:Rat)-10*(K:Rat)≤(S.oldLoad x:Rat))
    (heavyHi : ∀ x∈Q,(S.oldLoad x:Rat)≤(μH:Rat)+22*(K:Rat))
    (empty : S.paidMarks=[])
    (oldW : ∀ i∈I,∀ u∈((V.roster Z A paint).date i).donors,((V.roster Z A paint).image i).image u∈W)
    (old : ∀ i,∀ u∈(J i).old,(J i).seed.image u∈Q→u∈(J i).originalAux)
    (split : ∀ x∈W,x∉Q)
    (stock : ∀ i∈I,mass (J i).originalSelected (tipCount _)≤10009*K)
    (min : ∀ i∈I,∀ u∈(J i).originalSelected++(J i).originalAux,10^50≤tipCount _ u)
    (initial : ∀ y∈W,forestLoad (Z.lightOriginalCredits (V.roster Z A paint) (cells Z A) W I) y≤
      forestLoad S.meter.selectedChildren y)
    (good : ∀ L X,valid L X→X.meter.Caps K p ∧ (∀ x∈Q,X.load Z x≤10300*K) ∧
      ∀ x∈Q,(targetsInto (Z.internalDebits++X.history) W x).length≤K/(10^90))
    (aux : ∀ x∈Q,mass I (fun i=>original_aux_bill Z (J i) x)≤10^33*K) :
    ∃ A₀ : Z.LightOutcome J Q W (10200*K) valid I S,A₀.done=I ∧
      (∀ x∈Q,9800*K≤A₀.last.load Z x ∧ A₀.last.load Z x≤10200*K) ∧
      (∀ x∈Q,∀ y∈Q,y≠x→mass A₀.last.paidMarks (LightMark.pair x y)≤2*K) := by
  let T := Z.light_program J Q W (10200*K) valid offer I S ready
  let B : Rat := 1/(11000*(r:Rat))
  have b0 : 0≤B := by
    unfold B
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr r0)))
  have oneM : 1000000≤K := Nat.le_trans (by decide +kernel) big
  have s0 : 0<K := by omega
  have small : μL≤10009*K := by omega
  have lo : 10000*(K:Rat)≤(μH:Rat)+(μL:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr sumLo
  have hi₀ : (μH:Rat)+(μL:Rat)≤10009*(K:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr sumHi
  have top := V.light_limit Z A r0 order paint
  have sub (out : Z.LightOutcome J Q W (10200*K) valid I S) : out.done.Sublist I := by
    exact Eq.mp (congrArg (List.Sublist out.done) out.all) (List.sublist_append_left _ _)
  have upper (x) (xq : x∈Q) (tr) (reach : T.run.Reached tr) :
      ((T.score (lightTest K B b0 (LightMark.single x) false).val
        (lightTest K B b0 (LightMark.single x) false).box).observed tr).2*(11000*(K:Rat))≤(μL:Rat)+12*(K:Rat) := by
    obtain ⟨events,U,h,_⟩ := T.exact_events tr reach
    rw [Z.measured_light_single_mean J Q W K r valid offer I S ready s0 r0 top x false rfl b0 tr events U reach h]
    exact V.stopped_scalar Z A paint fair oneM small (sub U) U.exact x xq
  have lower (x) (xq : x∈Q) (tr events)
      (U : Z.LightOutcome J Q W (10200*K) valid I S) (reach : T.run.Reached tr)
      (read : T.read tr=some (events,U)) (full : U.done=I) :
      (μL:Rat)-2*(K:Rat)≤((T.score (lightTest K B b0 (LightMark.single x) true).val
        (lightTest K B b0 (LightMark.single x) true).box).observed tr).2*(11000*(K:Rat)) := by
    rw [Z.measured_light_single_mean J Q W K r valid offer I S ready s0 r0 top x true rfl b0 tr events U reach read]
    have plain := Z.light_program_unbanned J Q W (10200*K) valid offer I S ready tr events U read
    have facts := good U.pending U.last U.intact
    have om := U.exact.missing_small Z pairs plain
      (fun i im=>oldW i ((sub U).subset im)) old split (physical_cells Z A).2.1 x xq
      (fun i im=>stock i ((sub U).subset im)) (fun i im=>min i ((sub U).subset im))
      (by simpa only [full] using initial) facts.1 (facts.2.1 x xq)
      (Nat.le_trans (mass_sublist (sub U) _) (aux x xq)) (facts.2.2 x xq)
    exact V.complete_scalar Z A paint fair oneM small full U.exact x xq om
  have pair (x) (xq : x∈Q) (y) (yq : y∈Q) (apart : y≠x) (tr) (reach : T.run.Reached tr) :
      ((T.score (lightTest K B b0 (LightMark.pair x y) false).val
        (lightTest K B b0 (LightMark.pair x y) false).box).observed tr).2*(11000*(K:Rat))≤(K:Rat) := by
    refine Z.measured_light_pair_mean valid offer I S ready b0 x y tr (by omega) reach ?_
    intro U events read
    have facts := good U.pending U.last U.intact
    have load (z) (zq : z∈Q) : mass U.last.paidMarks (LightMark.single z)≤10300*K := by
      have cap := facts.2.1 z zq
      change U.last.oldLoad z+mass U.last.paidMarks (LightMark.single z)≤10300*K at cap
      omega
    exact U.exact.pair_entry_small Z pairs x y (Ne.symm apart) yq (by omega) old split
      (fun i im=>stock i ((sub U).subset im)) (fun i im=>min i ((sub U).subset im))
      (load x xq) (load y yq) (Nat.le_trans (mass_sublist (sub U) _) (aux y yq))
  apply Z.finish_measured_light J Q W K r valid offer I S ready b0 Rat.le_refl rfl big hi
    (μH:Rat) (μL:Rat) lo hi₀ heavyLo heavyHi empty upper lower pair
    (light_queries_bound T Q b0 s0 small upper pair)
  · intro x xq tr ev U reach read e em a ea
    exact (Z.light_fit_all J Q W (10200*K) K r valid offer I S ready s0 r0 top empty
      tr ev U read e em a ea).1 x
  · intro x xq y yq apart tr ev U reach read e em a ea
    exact (Z.light_fit_all J Q W (10200*K) K r valid offer I S ready s0 r0 top empty
      tr ev U read e em a ea).2 x y

end BHPT.SmallCore.Regular.Layout.SelectedInputFamily
