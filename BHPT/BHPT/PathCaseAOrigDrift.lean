module
public import BHPT.PathCaseAOrigRow
public import BHPT.PathCaseAOrigBank

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
variable {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}

open AtomDecomposition
variable {C err : Rat} {L : Fin g→Nat} {exp : Nat} {price : Rat}

variable {B : BulkBoard R v c} {hk : (A.cur.A i).1<(U i).newOrder.length}


open BulkSnapshot
variable {r d j k l : Nat} {P : NativeAnchorPaint v g c}
    {s a η δ : Rat} {z : Fin v}

namespace BulkBoard

variable {pair cap b : Nat}

structure OriginalRails (B : BulkBoard R v c) (U : AtomDecomposition F K) (r pair cap b d : Nat) (i : Fin g) where
  meeting : ∀ j,(U j).MeetingOlder
  radius : 2*r≤B.reach
  pair0 : 0<pair
  cap0 : 0<cap
  degree : Nat
  bounded : ∀ x,(rosterIncidence B.bank.roster x).length≤degree
  pairB : Nat
  hostB : Nat
  pairs : cap+b≤pairB*pair
  hosts : Series (fun i => 2*(U i).linkCount+(U i).newOrder.length)≤hostB*cap
  size : (U i).newOrder.length+((U i).skeleton.length+7)*(degree+1)^B.reach+
      2*pairB+2*(cap+b)+hostB≤d

theorem OriginalRails.support (path : B.OriginalRails U r pair cap b d i) (good : U.Sound)
    (state : A.ShortReady B.bank.roster B.reach pair cap b)
    (h : (A.cur.A i).1<(U i).newOrder.length) :
    FixedQueryGood B.geometry r i ((A.cur.A i).2.directLabels h) ∧
    anchorReject (A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard h)
       ((A.cur.A i).2.earlierLabels h) ((A.cur.A i).2.directLabels h))≤d := by
  obtain ⟨priced,guests,hosts,rosterOK,radiusOK,pairOK,hostOK⟩ := state
  have f := A.cur.current_fixed_query good path.meeting guests hosts i h r (radiusOK.symm ▸ path.radius)
  rw [rosterOK] at f
  refine ⟨f,Nat.le_trans (A.cur.S.rejected i _ _ _) ?_⟩
  have guard := A.cur.full_guard_bound good i h path.degree path.pairB (cap+b) path.hostB
    (fun x => by rw [rosterOK]; exact path.bounded x) (by rw [pairOK]; exact path.pair0)
    (by rw [hostOK]; exact path.cap0)
    (fun x => Nat.le_trans (priced.raw_degrees good x).1 (by simpa only [pairOK,hostOK] using path.pairs))
    (fun x => by simpa only [hostOK] using (priced.raw_degrees good x).2)
    (Nat.le_trans (A.cur.total_anchor_charge_le good priced.stocks) (by rw [hostOK]; exact path.hosts))
  rw [radiusOK] at guard
  exact Nat.le_trans guard path.size

def OriginalPosted (B : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (pair cap b : Nat) (M : NativeAnchorRun good p A W) :=
  M.Consistent (fun X => X.ShortReady B.bank.roster B.reach pair cap b)
    (fun X i h row => row.tags=(aux P).tags B.status B.tape ∧
      row.charge=anchorCharge U i ((U i).current (X.cur.A i).1 h))

end BulkBoard

namespace BulkReport
variable (T : BulkReport B i)

theorem at_current_original
    (order : ∀ i,(D i).newOrder=(U i).newOrder) (early : B.Earlier) (rad : 2*r≤B.reach) (pay : T.factor≠0)
    (base : B.NewBase P i) (cost : D.Costed w N limit) (dom : D.Recrop U)
    (M : NativeAnchorRun good p A W) (hit : M.Reaches Z tr) (names : B.label=Z.cur.label)
    (row : A.cur.AnchorRow i hk p)
    (same : row.tags=(aux P).tags B.status B.tape)
    (old : FixedQueryGood B.geometry r i ((A.cur.A i).2.directLabels hk))
    (e0 : 0≤err)
    (priced : B.Quoted P r i ((A.cur.A i).2.directLabels hk)
      (A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard hk)
       ((A.cur.A i).2.earlierLabels hk) ((A.cur.A i).2.directLabels hk)) err) :
    Box (rowMean row ((T.pulse.onOriginal U).entry A i))
      ((U.fixedTest i [] ((U i).current (A.cur.A i).1 hk):Rat)*err) := by
  let y := (U i).current (A.cur.A i).1 hk
  rw [T.at_row_original row dom early M hit names (B.label i y)]
  apply dom.sitePost_box cost R B.label B.slots B.edges i .primary [] _ err e0
  apply T.price_now_original row y e0
  intro t m hz x hw live
  have fresh : y∈(D i).newOrder := (order i).symm ▸ List.getElem_mem hk
  rw [row_mean_is_native_observation,same]
  exact priced t live.2.1 (base t m _ hz fresh) (T.item t x)
    (fun _ => T.extended_original dom rad pay early M hit names m hz old x hw live)

end BulkReport
variable {pair cap b : Nat}
namespace BulkReport
variable (T : BulkReport B i) (order : ∀ i,(D i).newOrder=(U i).newOrder) (early : B.Earlier) (pay : T.factor≠0)
    (base : B.NewBase P i) (cost : D.Costed w v limit) (dom : D.Recrop U)
    (e0 : 0≤err) (path : B.OriginalRails U r pair cap b d i)
    (quotes : B.AllRows P r d i p err)
    (names : B.label=Z.cur.label)

include order early pay base cost dom e0 path quotes names
theorem accumulate_on_original (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : B.OriginalPosted P pair cap b M) (hit : M.Reaches Z tr) :
    Box ((T.pulse.onOriginal U).compensator M tr)
      (((scheduledWeights U (atOne i (U.tariff [])) W).sum:Rat)*err) := by
  induction M generalizing tr with
  | finish A _ =>
    change Box 0 (((0:Nat):Rat)*err)
    rw [Rat.natCast_ofNat,Rat.zero_mul]
    exact ⟨by decide,by decide⟩
  | draw A j W hj row next ih =>
    cases tr with
    | nil => exact False.elim hit
    | cons u t =>
      have pos : 0<row.mass u := hit.choose
      have rest := ih u pos (A.cur.todo_balance_step good j bal (row.paid u pos).val)
        (ok.2.2 u pos) (hit.choose_spec)
      rw [BulkPulse.compensator,dite_eq_left pos,
        A.cur.scheduled_weights_step _ j W bal hj,List.sum_cons,Rat.natCast_add,Rat.add_mul]
      refine Box.add ?_ rest
      by_cases same : j=i
      · subst j
        rw [atOne,ite_eq_left (Eq.refl i)]
        obtain ⟨old,guard⟩ := path.support good ok.1 hj
        have tags := ok.2.1.1
        have mass := row.bounds
        rw [tags] at mass
        have j := (good i).earlierSmall ((U i).current (A.cur.A i).1 hj)
        simp only [AnchorTopology.earlier,List.length_append] at j
        have two : ((A.cur.A i).2.directLabels hj).length≤2 := by
          change (((U i).direct ((U i).current (A.cur.A i).1 hj)).map (A.cur.A i).2.label).length≤2
          rw [List.length_map]
          omega
        have h := quotes _ two old _ guard mass
        exact T.at_current_original order early path.radius pay base cost dom
          (.draw A i W hj row next) hit names row tags old e0 h
      have eq : (T.pulse.onOriginal U).entry A j = (fun _ => 0) := by
        funext
        rw [BulkPulse.entry,ite_eq_right same]
      rw [eq,rowMean,reveal_average_const,atOne,ite_eq_right same,Rat.natCast_ofNat,Rat.zero_mul]
      exact ⟨by decide,by decide⟩

theorem drift_on_original (M : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : B.OriginalPosted P pair cap b M) (hit : M.Reaches Z tr)
    (ready : U.Ready L w v exp price C) :
    Box ((T.pulse.onOriginal U).compensator M tr/(v:Rat)) (6*err) := by
  let G := atOne i (U.tariff [])
  have fit := BulkCard.fixed ready i
  have spent : (scheduledWeights U G W).sum≤6*v :=
    Nat.le_trans (BulkPulse.scheduled_total M bal (path_recrop_refl U) G) fit.sum
  have paid := AtomDecomposition.divide_price fit.unit_pos
      (show (scheduledWeights U G W).sum*1≤6*v by rw [Nat.mul_one]; exact spent) e0
  rw [Rat.natCast_ofNat,Rat.mul_one,Rat.natCast_ofNat] at paid
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr fit.unit_pos))
  have virt : Box (v:Rat)⁻¹ (v:Rat)⁻¹ := ⟨by grind,Rat.le_refl⟩
  rw [Rat.div_def]
  apply ((T.accumulate_on_original order early pay base cost dom e0 path quotes names M bal ok hit).mul virt).weaken
  rw [Rat.mul_assoc,←Rat.div_def]
  exact paid

end BulkReport
end BHPT.AtomPrep.PinMerge
