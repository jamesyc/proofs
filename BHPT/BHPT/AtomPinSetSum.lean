module
public import BHPT.AtomPinTapeCredit

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies

open Coins Nibble PinColor
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

private theorem single_host_sum (f : Fin v→Rat) (x : Fin v) :
    anchorSum (fun y => if x=y then f y else 0)=f x := by
  unfold anchorSum
  have eq : (fun y => if x=y then f y else 0)=(fun y => if decide (x=y) then f y else 0) := by
    funext y
    by_cases h : x=y <;> simp [h]
  rw [eq,←sum_filter_as_ite]
  have same : ((List.finRange v).filter (fun y => decide (x=y))).Perm [x] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).filter _) (by simp)).mpr
      (fun y => by simp [eq_comm])
  rw [rat_sum_perm same]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

private theorem histogram_sum {α : Type} (E : List α) (tip : α→Fin v) (f : Fin v→Rat) :
    anchorSum (fun y => f y*((E.countP (fun a => decide (tip a=y))):Rat))=
      (E.map (fun a => f (tip a))).sum := by
  induction E with
  | nil => simp only [List.countP_nil,Rat.natCast_ofNat,Rat.mul_zero,anchorSum,rat_sum_const,List.map_nil,List.sum_nil]
  | cons h E ih =>
    have bump (y : Fin v) :
        (↑((h::E).countP (fun a => decide (tip a=y))):Rat)=
            (if tip h=y then 1 else 0)+(E.countP (fun a => decide (tip a=y)):Rat) := by
      by_cases m : tip h=y
      · simp [m,Rat.add_comm]
      · simp [m,Rat.zero_add]
    have e : (fun y => f y*((↑((h::E).countP (fun a => decide (tip a=y))):Rat)))=
        (fun y => (if tip h=y then f y else 0)+f y*((E.countP (fun a => decide (tip a=y))):Rat)) := by
      funext y
      rw [bump,Rat.mul_add]
      by_cases m : tip h=y <;> simp [m]
    rw [e,anchorSum,rat_sum_map_add]
    change anchorSum (fun y => if tip h=y then f y else 0)+
      anchorSum (fun y => f y*((E.countP (fun a => decide (tip a=y))):Rat))=_
    rw [ih,single_host_sum]
    rfl

/-- Read the same signed observable either as a host-indicator sum
or as a sum over all actual selected physical copies. -/
theorem selected_tip_sum (h : {h // h∈H}) (f : Fin v→Rat) :
    anchorSum (fun y => f y*indicator ((B.fibre h).bank.any
      (fun j => decide ((B.copyName j).tip=y))))=
      ((B.fibre h).bank.map (fun k => f ((B.copyName k).tip))).sum := by
  have e (y : Fin v) :
      indicator ((B.fibre h).bank.any (fun j => decide ((B.copyName j).tip=y)))=
        ((B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip=y)):Rat) := by
    rw [B.fibre_tip_count]
    split <;> simp_all [indicator]
  simp only [e]
  exact histogram_sum (B.fibre h).bank (fun a => (B.copyName a).tip) f

private theorem rat_sum_exchange {α β : Type} (A : List α) (B : List β) (f : α→β→Rat) :
    (A.map (fun a => (B.map (f a)).sum)).sum=
      (B.map (fun b => (A.map (fun a => f a b)).sum)).sum := by
  induction A with
  | nil => simp only [List.map_nil,List.sum_nil,rat_sum_const,Rat.mul_zero]
  | cons a A ih =>
    simp only [List.map_cons,List.sum_cons,ih,rat_sum_map_add]

private theorem exact_credit_set {α : Type} (L : List α) (tip : α→Fin v)
    (Y : List (Fin v)) (nd : Y.Nodup) :
    L.countP (fun k => decide (tip k∈Y))=
      (Y.map (fun y => L.countP (fun k => decide (tip k=y)))).sum := by
  induction Y with
  | nil => simp
  | cons y Y ih =>
    have e (k : α) :
        (if tip k∈y::Y then 1 else 0)=(if tip k=y then 1 else 0)+(if tip k∈Y then 1 else 0) := by
      by_cases b : tip k=y
      · simp [b,(List.nodup_cons.mp nd).1]
      · simp [b]
    have count (T : List α) (q : α→Prop) [DecidablePred q] :
        T.countP (fun a => decide (q a))=(T.map (fun a => if q a then 1 else 0)).sum := by
      induction T with
      | nil => rfl
      | cons a T ih =>
        by_cases b : q a <;> simp [b,ih,Nat.add_comm]
    have m : L.countP (fun k => decide (tip k∈y::Y))=
        L.countP (fun k => decide (tip k=y))+L.countP (fun k => decide (tip k∈Y)) := by
      rw [count,count,count,List.map_congr_left (fun k _ => e k),Graph.sum_map_add]
    simp only [List.map_cons,List.sum_cons,m,ih (List.nodup_cons.mp nd).2]

noncomputable def setScores (w : SourceWeights H) (Y : List (Fin v)) : List (PinSample.FibreScore B.Copy) :=
  H.attach.map (fun h => (B.fibre h,B.weightedValue h (w h) (fixedSetValue Y)))

theorem set_stock (w : SourceWeights H) (Y : List (Fin v)) :
    (B.setScores w Y).map Prod.fst=B.stock := by
  simp only [setScores,stock,List.map_map,Function.comp_def]

theorem set_drift_exact (w : SourceWeights H) (Y : List (Fin v)) (nd : Y.Nodup) :
    ((B.setScores w Y).map PinSample.FibreScore.mean).sum=
      (Y.map (B.fixedDrift w)).sum := by
  unfold setScores fixedDrift
  simp only [List.map_map,Function.comp_def]
  let H' := H.attach
  let Count (h : {h // h∈H}) (y : Fin v) :=
    ((B.fibre h).bank.countP (fun k => decide ((B.copyName k).tip=y)):Rat)
  let Base (h : {h // h∈H}) := (Series (w h):Rat)*((B.fibre h).bank.length:Rat)⁻¹
  have hmean (h : {h // h∈H}) (_ : h∈H') :
      PinSample.FibreScore.mean (B.fibre h,B.weightedValue h (w h) (fixedSetValue Y))=
        (Y.map (fun y => Base h*Count h y)).sum := by
    rw [PinSample.FibreScore.mean]
    change PinSample.takeMean (B.fibre h).bank h.val.pins
      (fun C => (B.weightedValue h (w h) (fixedSetValue Y) C:Rat))=_
    rw [B.weighted_set_mean,exact_credit_set (B.fibre h).bank (fun k => (B.copyName k).tip) Y nd,cast_sum_nat,
      List.map_map,rat_sum_map_scale]
    unfold Base Count
    simp only [Function.comp_def]
    grind
  rw [List.map_congr_left hmean,rat_sum_exchange]
  congr 1
  apply List.map_congr_left
  intro y _
  congr 1
  apply List.map_congr_left
  intro h _
  unfold Base Count
  grind

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
