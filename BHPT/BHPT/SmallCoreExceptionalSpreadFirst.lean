module
public import BHPT.SmallCoreExceptionalSpreadDonorStock
public import BHPT.SmallCoreExceptionalSpreadSampleBook

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected DiffuseOwner ExceptionalSpread
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (A : Z.NativeAuxTape) (S : Z.NativeSpreadProgram A)
variable {x : Fin (m+1+p)} (hx : x∈spreadLabels Z A)

include hx in
private theorem donor_away (active : p≤20*(spreadLabels Z A).length) :
    x∉Z.exceptionPassive++A.M.assisted++Z.restLabels := by
  have xu := label_sub Z A.M .spread hx
  intro h
  have nd := List.nodup_append.mp Z.exception_separate
  rcases List.mem_append.mp h with inner|outside
  · rcases List.mem_append.mp inner with passive|assisted
    · exact (List.nodup_append.mp nd.1).2.2 x (A.peel.remain xu) x passive rfl
    · unfold AuxMenu.assisted at assisted
      rw [ite_eq_right (Nat.not_lt.mpr active),List.append_nil] at assisted
      split at assisted
      · exact label_separate Z A.M .spread .cyclic (by decide) x hx assisted
      · exact List.not_mem_nil assisted
  · exact nd.2.2 x (List.mem_append_left _ (A.peel.remain xu)) x outside rfl

include hx in
theorem native_spread_reverse_stock (real : A.DonorStock Z)
    (active : p≤20*(spreadLabels Z A).length) :
    targetsInto (Z.internalDebits++A.last) Z.restLabels x=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y blocked
  obtain ⟨found,group⟩ := List.mem_filter.mp blocked
  obtain ⟨e,prior,identified⟩ := List.mem_map.mp found
  obtain ⟨em,contact⟩ := List.mem_filter.mp prior
  have ex : endpoint e x := (of_decide_eq_true contact : x=e.low ∨ x=e.high)
  have ey : endpoint e y := identified ▸ other_is_endpoint x e
  exact (mem_debitForest.mp
    (real e x (label_sub Z A.M .spread hx) (donor_away Z A hx active) ex
      ⟨y,of_decide_eq_true group,ey⟩)).2 em

noncomputable abbrev sampleMarker := fun u : Fin (Z.exceptionalFamily x).order =>
  decide (u∈(S.source x hx).sample++(S.source x hx).extra)

/-- The first genuine adaptive sample can start on the now-checked
native slate. No abstract donor contact cap is an input: both
directions of the initial W-to-spread cut have zero physical charge. -/
theorem native_spread_first (real : A.DonorStock Z) (rates : A.DonorBound Z)
    (active : p≤20*(spreadLabels Z A).length) (sc : Scale n R δ)
    (ok : Accepted G n R (kept F m D)) (thin : 40*BlockClass.theta R≤β)
    (pSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    let L := (S.timeline x hx).lead
    let marker := sampleMarker Z A S hx
    Nonempty (SampleCore (Z.exceptionalFamily x) (Z.internalDebits++A.last)
      (L.filter marker) (spreadLabels Z A) Z.restLabels [] []
      (spreadFloor (spreadLabels Z A).length) x L marker) := by
  let T := Z.exceptionalFamily x
  let L := (S.timeline x hx).lead
  let Q := spreadLabels Z A
  let W := Z.restLabels
  let marker := sampleMarker Z A S hx
  let J := S.source x hx
  let b := coreBudget n R
  let dLoss := W.length/10+b
  have xu := label_sub Z A.M .spread hx
  let base := A.M.original x xu
  have auxSub : J.sample++J.extra⊆base.roster :=
    fun _ h => J.support (List.mem_append_left _ h)
  have cs : T.coreLabels.length≤b := (Z.exceptional_profile sc ok A.peel.remain x xu).2.2.1
  have nd := (S.timeline x hx).core.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have leadND := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have leadOrder := (List.pairwise_append.mp (List.pairwise_append.mp (S.timeline x hx).order).1).1
  have leadCore : L⊆T.coreLabels := fun _ h => (S.timeline x hx).core.mem_iff.mp
    (List.mem_append_left _ (List.mem_append_left _ h))
  have fit : L.length≤b := Nat.le_trans (leadND.length_le_of_subset leadCore) cs
  have qToU := label_sub Z A.M .spread
  have usub : A.U⊆Z.exceptionActive := A.peel.remain
  have un := (List.nodup_append.mp (active_geometry Z A.peel).1).1
  obtain ⟨_,_,_,_,bigW,_,bFit⟩ := Z.small_concrete_rates usub un sc thin pSmall
  have wall : p≤W.length := by
    change (Z.exceptionPassive++A.U).length≤W.length at bigW
    simp only [List.length_append,show Z.exceptionPassive.length=p by simp [exceptionPassive]] at bigW
    omega
  have reserve : 1+b+dLoss≤W.length := by
    have big := S.large
    change b≤W.length/1000 at bFit
    unfold dLoss
    omega
  have sep : ∀ y∈W,y∉Q := fun y yw yq =>
    (List.nodup_append.mp Z.exception_separate).2.2 y
      (List.mem_append_left _ (A.peel.remain (qToU yq))) y yw rfl
  have wnd := (List.nodup_append.mp Z.exception_separate).2.1
  have count : 1000*(L.filter marker).length≤Q.length := by
    have perm : (L.filter marker).Perm J.sample := (S.timeline x hx).sampleExact
    rw [perm.length_eq]
    have one := DegreeLedger.sum_map_le J.sample (fun _ => 10^50) (tipCount T)
      (fun u h => (base.bounds u (auxSub (List.mem_append_left _ h))).1)
    change mass J.sample (fun _ => 10^50)≤mass J.sample (tipCount T) at one
    rw [mass_const] at one
    have a : mass J.sample (tipCount T)≤2*p := by
      have h := J.sampleWeight.2
      change 1000*mass J.sample (tipCount T)≤1001*p at h
      omega
    change p≤20*Q.length at active
    omega
  have enough : 0<spreadFloor Q.length := by unfold spreadFloor; have h := S.positive; change p≤20*Q.length at active; omega
  have cSep : ∀ u,marker u=true→∀ v,marker v=true→¬T.graph.Adj u v := by
    intro u hu v hv
    exact base.independent u (auxSub (of_decide_eq_true hu)) v (auxSub (of_decide_eq_true hv))
  let room : Assisted.Room Q W (busyForest [] (20*p)) [] (spreadFloor Q.length)
      (L.filter marker).length b 0 0 dLoss 0 :=
    spread_sample_room Q W [] [] p (L.filter marker).length b 0 dLoss S.positive
      (by simp [mass]) (by simpa using count) (by simpa using reserve) sep S.labelND wnd
  have empty : busyForest ([] : List (Fin (m+1+p)×Nat)) (20*p)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hm
    have high := of_decide_eq_true (List.mem_filter.mp hm).2
    change 20*p≤forestLoad [] u at high
    have hp := S.positive
    change 20*p≤0 at high
    omega
  let room' : Assisted.Room Q W [] [] (spreadFloor Q.length) (L.filter marker).length b 0 0 dLoss 0 := empty ▸ room
  let start := empty_spread_start T (debitForest (Edge.graphComplete (m+1+p)) (Z.internalDebits++A.last)) x
  obtain ⟨R,h₁,h₂⟩ := build_actual_run room' marker base.root start (spreadMoves L marker)
    (by intro a h; obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; rfl)
    (by rw [spread_move_sites]; exact leadND)
    (by rw [spread_move_sites]; exact leadOrder)
    (by simpa only [spreadMoves,List.length_map] using fit)
    (by rw [spread_sample_sites]; exact Nat.le_refl _) enough (by simp) cSep
    (fun y yw => by rw [Z.native_spread_stock A real active y yw]; simp)
    rates
    (fun y yq => by rw [Z.native_spread_reverse_stock A yq real active]; exact Nat.zero_le _)
    (by simp)
  exact ⟨⟨rfl,R,h₁,h₂⟩⟩

end BHPT.SmallCore.Regular.Layout
