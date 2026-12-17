module
public import BHPT.PathCaseAPairArrival
public import BHPT.PathCaseAOrigDrift
public import BHPT.TerminalPhysicalPredictable

@[expose] public section

/-! The upper cap keeps the original timed predecessors and uses the
same cropped arrival fare; its predictable charge is formed from
the actual cumulative weighted tariff, not an atomwise overestimate. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition BulkSnapshot
variable {v g K d c r pair cap b : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)} {p C M η : Rat}
    {good : U.Sound} {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}

private theorem post_original_host {v F t a b l p M : Rat}
    (upper : v*t≤F+l*p) (f0 : 0≤a) (f1 : a≤M*b) (l0 : 0≤l) (p0 : 0≤p) :
    v*(t*a)≤F*a+b*(l*p*M) := by
  have s := Rat.mul_le_mul_of_nonneg_right upper f0
  have q := Rat.mul_le_mul_of_nonneg_left f1 (Rat.mul_nonneg l0 p0)
  grind

variable (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (path : ∀ i,H.OriginalRails U r pair cap b d i)
    (bounded : ((aux P).tags H.status H.tape).Bounded C)
    (full : ∀ i (Y : Trace v),Y.length≤2→FixedQueryGood H.geometry r i Y→
      Box (anchorSum (((aux P).tags H.status H.tape).raw i Y)-(v:Rat)) (η*(v:Rat)))
    (e0 : 0≤η) (p0 : 0≤p)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.OriginalPosted P pair cap b N) (reach : N.Reaches Z tr)

include path bounded full e0 p0 bal ok reach in
theorem path_forecast_at_host (z : Fin v) (f : SourceFare F) (w : SourceWeight F)
    (quoted : ∀ i x,0≤f i x ∧ f i x≤M*(w i x:Rat)) :
    (v:Rat)*fareMean f z N tr ≤
      futureBill A (tagFare U Z.cur.label ((aux P).tags H.status H.tape) f z)+
      ((scheduledWeights U w W).sum:Rat)*(rowLoss v d C η*p*M) := by
  induction N generalizing tr with
  | finish Z done =>
    rw [bill_empty done,fareMean,Rat.mul_zero]
    change 0≤0+((0:Nat):Rat)*_
    rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]
    exact Rat.le_refl
  | draw Q i W hk row next ih =>
    cases tr with
    | nil => exact False.elim reach
    | cons u tail =>
      obtain ⟨pos,rest⟩ := reach
      have suf := ih u pos (Q.cur.todo_balance_step good i bal (row.paid u pos).val)
        (ok.2.2 u pos) rest
      have hit : (NativeAnchorRun.draw Q i W hk row next).Reaches Z (u::tail) := ⟨pos,rest⟩
      obtain ⟨far,paid⟩ := (path i).support good ok.1 hk
      have j := (good i).earlierSmall ((U i).current (Q.cur.A i).1 hk)
      simp only [AnchorTopology.earlier,List.length_append] at j
      have two : ((Q.cur.A i).2.directLabels hk).length≤2 := by
        change (((U i).direct ((U i).current (Q.cur.A i).1 hk)).map (Q.cur.A i).2.label).length≤2
        rw [List.length_map]
        omega
      have bound := ((aux P).tags H.status H.tape).raw_interval bounded i _ two
      have c0 : 0≤C := Rat.le_trans (by decide) bounded.one
      have same := ok.2.1.1
      have h := row.bounds z
      rw [same] at h
      have a := charge_chosen_host _ _ z bound e0 paid c0 (full i _ two far) h
      have z0 := quoted i ((U i).current (Q.cur.A i).1 hk)
      have j := post_original_host a z0.1 z0.2 (row_loss_nonneg v d c0 e0) p0
      rw [←same] at j
      rw [fareMean,dite_eq_left pos,Rat.mul_add,
        Q.cur.scheduled_weights_step w i W bal hk,List.sum_cons,Rat.natCast_add,Rat.add_mul,
        bill_draw (good:=good) i row pos]
      have eq : tagFare U Z.cur.label ((aux P).tags H.status H.tape) f z i
          ((U i).current (Q.cur.A i).1 hk) =
          row.tags.raw i ((Q.cur.A i).2.directLabels hk) z * f i ((U i).current (Q.cur.A i).1 hk) := by
        rw [tagFare,direct_read _ hit i hk,same]
      rw [eq,nextFare,dite_eq_left hk]
      have step := rat_add_le j suf
      exact Rat.le_trans step (by grind)


private theorem path_tariff_loss {w v d c₀ : Nat} (h : w≤12*v*v)
    (rate : (v:Rat)*p≤(c₀:Rat)) (p0 : 0≤p) (e0 : 0≤η) (m0 : 0≤M) (c0 : 0≤C) :
    (w:Rat)*(rowLoss v d C η*p*M)≤singleLoss v d c₀ C η M := by
  have a := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at a
  have l := row_loss_nonneg v d c0 e0
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.mul_nonneg (Rat.mul_nonneg l p0) m0)
  have n := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤12) (Rat.natCast_nonneg (a:=v))) l
  have t := Rat.mul_le_mul_of_nonneg_right rate (Rat.mul_nonneg n m0)
  unfold singleLoss
  grind


variable (crop : D.Recrop U) {limit : Fin g→Nat} {w : Nat}
    (cost : D.Costed w v limit) (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))

noncomputable def pathTaggedArrival (f : Edge v) : Rat :=
  let a := H.measuredArrivalFare f.low f.high
  let b := H.measuredArrivalFare f.high f.low
  let T := (aux P).tags H.status H.tape
  (v:Rat)*(A.cur.realizedFare a f.high+A.cur.realizedFare b f.low)+
    (newBill U (tagFare U Z.cur.label T a f.high)+newBill U (tagFare U Z.cur.label T b f.low))

include crop cost price path bounded full e0 p0 bal ok reach in
theorem path_pair_mean_le_tagged {c₀ : Nat} (rate : (v:Rat)*p≤(c₀:Rat))
    (empty : ∀ i,(A.cur.A i).1=0) (f : Edge v) :
    (v:Rat)*H.pathArrivalMean N f tr ≤ pathTaggedArrival H P (A:=A) (Z:=Z) f+
      2*singleLoss v d c₀ C η (H.floor⁻¹*H.amp) := by
  let m := H.floor⁻¹*H.amp
  have m0 : 0≤m := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr H.bank.positive))
    (Rat.le_trans (by decide) H.window.constant)
  have all : U.Recrop U := ⟨fun _=>rfl,fun _=>rfl,fun _=>rfl,
    fun _ a p=>⟨a,p,List.Subset.refl _,List.Subset.refl _⟩⟩
  have sz := Nat.le_trans (BulkPulse.scheduled_total N bal all (U.tariff [])) price.sum
  have loss := path_tariff_loss (d:=d) sz rate p0 e0 m0 (Rat.le_trans (by decide) bounded.one)
  have one (y z : Fin v) : (v:Rat)*fareMean (H.measuredArrivalFare y z) z N tr≤
      newBill U (tagFare U Z.cur.label ((aux P).tags H.status H.tape) (H.measuredArrivalFare y z) z)+
        singleLoss v d c₀ C η m := by
    have x := path_forecast_at_host H P path bounded full e0 p0 N bal ok reach
      z (H.measuredArrivalFare y z) (U.tariff []) (H.original_arrival_price crop cost y z)
    rw [future_all empty] at x
    exact Rat.le_trans x (rat_add_le Rat.le_refl loss)
  have x := rat_add_le (one f.low f.high) (one f.high f.low)
  unfold BulkBoard.pathArrivalMean pathTaggedArrival
  dsimp only
  grind

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
