module
public import BHPT.AtomAnchorObservation
public import BHPT.AtomAdaptiveRun

@[expose] public section

/-! Predictable variance on the literal paid native run. The
observation follows the exact positive successor rather than
replaying labels against a newly sampled or assumed fixed row. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}

inductive ActualWatch (s : Rat) :
    {A : NativeAnchorState D v O E}→{W : List (Fin g)}→NativeAnchorRun good p A W→Type where
  | finish {A : NativeAnchorState D v O E} {done : A.cur.done} :
    ActualWatch s (NativeAnchorRun.finish A done)
  | draw {A : NativeAnchorState D v O E} {i : Fin g} {W : List (Fin g)}
      {hk : (A.cur.A i).1<(D i).newOrder.length}
      {row : A.cur.AnchorRow i hk p}
      {next : ∀ u,∀ h : 0<row.mass u,NativeAnchorRun good p (A.next good i row u h) W}
      (stage : AnchorStage v p s) (same : stage.reveal.mass []=row.mass)
      (sub : ∀ u,∀ h : 0<row.mass u,ActualWatch s (next u h)) :
    ActualWatch s (NativeAnchorRun.draw A i W hk row next)

namespace ActualWatch
variable {s : Rat} {A : NativeAnchorState D v O E} {W : List (Fin g)}
    {R : NativeAnchorRun good p A W}

def reached : ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)}
    {R : NativeAnchorRun good p A W},ActualWatch s R→Trace v→Prop
  | _,_,_,.finish,tr => tr=[]
  | _,_,_,.draw _ _ _,[] => False
  | _,_,_,.draw (row:=row) _ _ sub,u::tr =>
      ∃ h : 0<row.mass u,reached (sub u h) tr

def ledger : ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)}
    {R : NativeAnchorRun good p A W},ActualWatch s R→Trace v→Int×List Rat
  | _,_,_,.finish,_ => (0,[])
  | _,_,_,.draw _ _ _,[] => (0,[])
  | _,_,_,.draw (row:=row) T _ sub,u::tr =>
      if h : 0<row.mass u then
        let (j,C) := ledger (sub u h) tr
        (T.jump [] u+j,T.credit []::C)
      else (0,[])

theorem mean_over_reached (T : ActualWatch s R) (f j : Test D v O E)
    (fit : ∀ U,U.cur.done→∀ tr,T.reached tr→f U tr≤j U tr) :
    R.mean f≤R.mean j := by
  induction T generalizing f j with
  | @finish A done => exact fit A done [] rfl
  | @draw A i W hk row next stage same sub ih =>
    simp only [mean,anchorSum]
    apply rat_sum_map_le
    intro y _
    by_cases m : 0<row.mass y
    · rw [dite_eq_left m,dite_eq_left m]
      exact Rat.mul_le_mul_of_nonneg_left
        (ih y m _ _ (fun U d tr h => fit U d (y::tr) ⟨m,h⟩)) (row.bounds y).1
    · rw [dite_eq_right m,dite_eq_right m]
      exact Rat.le_refl

theorem positive_credits (T : ActualWatch s R) (s0 : 0≤s) (L : Trace v) (h : T.reached L) :
    ∀ a∈(T.ledger L).2,0≤a := by
  induction T generalizing L with
  | finish => intro a h; cases h
  | @draw A i W hk row next stage same sub ih =>
    cases L with
    | nil => exact False.elim h
    | cons b L =>
      obtain ⟨m,t⟩ := h
      intro a hit
      change a∈(if h : 0<row.mass b then
        let (j,C) := (sub b h).ledger L
        (stage.jump [] b+j,stage.credit []::C) else (0,[])).2 at hit
      rw [dite_eq_left m] at hit
      change a∈stage.credit []::((sub b m).ledger L).2 at hit
      rcases List.mem_cons.mp hit with (rfl|remain)
      · exact stage.credit0 s0 []
      · exact ih b m L t a remain

theorem scaled_moment (T : ActualWatch s R) (s0 : 0≤s) :
    R.mean (fun _ tr => scaledAnchorMoment s (T.ledger tr).1 (T.ledger tr).2)≤1 := by
  induction T with
  | finish =>
    change (1+s)^(0:Int)/(1:Rat)≤1
    rw [Rat.zpow_zero,Rat.div_def,Rat.mul_inv_cancel _ (by decide : (1:Rat)≠0)]
    exact Rat.le_refl
  | @draw A i W hk row next stage same sub ih =>
    let q := (1+s:Rat)
    have q0 : 0<q := by dsimp [q]; grind
    let E₀ := stage.price []
    have E0 : 0<E₀ := stage.price_pos s0 []
    let Z (u : Fin v) := E₀⁻¹*(row.mass u*q^(stage.jump [] u))
    let F (u : Fin v) := if h : 0<row.mass u then row.mass u*
      (next u h).mean (fun _ tr => scaledAnchorMoment s
        ((ActualWatch.draw stage same sub).ledger (u::tr)).1
        ((ActualWatch.draw stage same sub).ledger (u::tr)).2) else 0
    change anchorSum F≤1
    have main := rat_sum_map_le (List.finRange v) F Z (fun u _ => by
      unfold F
      by_cases m : 0<row.mass u
      · rw [dite_eq_left m]
        have shape (tr : Trace v) :
            (ActualWatch.draw stage same sub).ledger (u::tr)=
              (stage.jump [] u+((sub u m).ledger tr).1,stage.credit []::((sub u m).ledger tr).2) := by
          simp only [ledger,dite_eq_left m]
        simp only [shape,scaled_moment_cons s s0,mean_scale]
        have base : 0≤q^(stage.jump [] u)/E₀ :=
          Rat.mul_nonneg (Rat.le_of_lt (Rat.zpow_pos q0)) (Rat.le_of_lt (Rat.inv_pos.mpr E0))
        have hi := Rat.mul_le_mul_of_nonneg_left (ih u m) base
        rw [Rat.mul_one] at hi
        have comp := Rat.mul_le_mul_of_nonneg_left hi (row.bounds u).1
        apply Rat.le_trans comp
        simp only [Z,Rat.div_def]
        grind
      · rw [dite_eq_right m]
        exact Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr E0))
          (Rat.mul_nonneg (row.bounds u).1 (Rat.le_of_lt (Rat.zpow_pos q0))))
    unfold Z at main
    rw [rat_sum_map_scale] at main
    have k := stage.moment_bound s0 []
    rw [same] at k
    have h := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt (Rat.inv_pos.mpr E0))
    change E₀⁻¹*anchorSum (fun u => row.mass u*q^(stage.jump [] u))≤E₀⁻¹*E₀ at h
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt E0)] at h
    exact Rat.le_trans main h

/-- Only actual positive paid paths incur the variance budget. -/
theorem upper_tail (T : ActualWatch s R) (s0 : 0≤s)
    (cap : ∀ tr,T.reached tr→(T.ledger tr).2.sum≤1/2) (a : Int) :
    (1+s)^a*R.mean (fun _ tr => indicator (decide (a≤(T.ledger tr).1)))≤2 := by
  let q : Rat := 1+s
  have q0 : 0<q := by dsimp [q]; grind
  have r := T.mean_over_reached
      (fun _ tr => q^a*indicator (decide (a≤(T.ledger tr).1)))
      (fun _ tr => 2*scaledAnchorMoment s (T.ledger tr).1 (T.ledger tr).2) (fun _ _ tr h => by
    let U := (T.ledger tr).2
    let z := (T.ledger tr).1
    have nn := T.positive_credits s0 tr h
    have pos := credit_price_positive U nn
    by_cases yes : a≤z
    · change q^a*indicator (decide (a≤z))≤2*scaledAnchorMoment s z U
      simp only [indicator,decide_eq_true_eq,ite_eq_left yes,Rat.mul_one]
      have p2 := credit_price_two U nn (cap tr h)
      have k := Martingale.int_power_mono s s0 yes
      have b := Rat.mul_le_mul_of_nonneg_left p2 (Rat.le_of_lt (Rat.zpow_pos (n:=a) q0))
      have c := Rat.mul_le_mul_of_nonneg_left k (by decide : (0:Rat)≤2)
      rw [Rat.mul_comm (q^a) 2] at b
      have d := Rat.le_trans b c
      have t := Rat.mul_le_mul_of_nonneg_right d (Rat.le_of_lt (Rat.inv_pos.mpr pos))
      rw [Rat.mul_assoc (q^a) (creditPrice U) _,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.mul_one] at t
      simpa only [scaledAnchorMoment,Rat.div_def,Rat.mul_assoc] using t
    · change q^a*indicator (decide (a≤z))≤2*scaledAnchorMoment s z U
      simp only [indicator,decide_eq_true_eq,ite_eq_right yes,Rat.mul_zero]
      exact Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.le_of_lt (Rat.zpow_pos q0))
        (Rat.le_of_lt (Rat.inv_pos.mpr pos))))
  rw [mean_scale,mean_scale] at r
  exact Rat.le_trans r (by
    have h := Rat.mul_le_mul_of_nonneg_left (T.scaled_moment s0) (by decide : (0:Rat)≤2)
    rwa [Rat.mul_one] at h)

end ActualWatch
end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
