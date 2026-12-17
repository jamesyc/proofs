module
public import BHPT.PathCaseAMarkDebit
public import BHPT.PathCaseAP1Reference

@[expose] public section

/-! The real designated parent supplies the unmodified orientation
used in P1's tilt. No second draw and no homogeneous law assumption
on the marks is used. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge PathCase.PTilt
variable {g K w l v c n A : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R v c)
    {H : List (HubPlacement v g)} {b M : Rat} {V : LoadProfile v}

noncomputable def preTiltParents (L : RosterJointBook H n A b M V)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (src : Fin (S.trim C high ok).body.jobs.length→Option (Fin v)) : ParentLaws C v where
  law t := L.cutLaw v0 b0 b1 m1 (src (S.locator C high ok t).1)
  secondary t :=
    let a := (S.locator C high ok t).1
    !(B.cell a).root.polarity (B.cell a).trials
      ((R.origin a).up (S.tip_parent C high ok t)).val

theorem pretilt_parent_shifted (L : RosterJointBook H n A b M V)
    (I : Input v) (Q : PathJointBook L I) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (t0 : 0<b/2) (t1 : b/2≤1) (u1 : 1≤M+b/2)
    (src : Fin (S.trim C high ok).body.jobs.length→Option (Fin v))
    (laws : ∀ j,(B.cell j).source=Q.cutLaw I.positive t0 t1 u1 (src j))
    (t : Tip C) (good : ∀ x,L.allowed (src (S.locator C high ok t).1) x=true) (y : Fin v) :
    let a := (S.locator C high ok t).1
    let p := (R.origin a).up (S.tip_parent C high ok t)
    (S.preTiltParents C high ok B L I.positive b0 b1 m1 src).shifted I.shift t y =
      (B.cell a).root.firstMass (B.cell a).trials y p := by
  intro a p
  let J := B.cell a
  have e : J.source=Q.cutLaw I.positive t0 t1 u1 (src a) := laws a
  have cli := L.cut_law_all I.positive b0 b1 m1 (src a) good
  have f : J.source.first=(L.law (src a)).first := by
    rw [e,PathJointBook.cutLaw,dite_eq_left good]
    change (Q.law (src a)).first=_
    rw [Q.exactLaw]
    rfl
  have k : J.source.second y=(L.law (src a)).second y+2*I.shift y := by
    rw [e,PathJointBook.cutLaw,dite_eq_left good]
    change (Q.law (src a)).second y=_
    rw [Q.exactLaw]
    rfl
  change (if !J.root.polarity J.trials p.val then (L.cutLaw I.positive b0 b1 m1 (src a)).second
      else (L.cutLaw I.positive b0 b1 m1 (src a)).first) y+
      (if !J.root.polarity J.trials p.val then 2*I.shift y else 0)=
    (J.source.orient (J.root.polarity J.trials p.val)).first y
  cases hz : J.root.polarity J.trials p.val
  · simp only [Bool.not_false,ite_true,EdgeLaw.orient,Bool.false_eq_true,ite_false,EdgeLaw.swap,cli.2.1,k]
  · simp only [Bool.not_true,Bool.false_eq_true,ite_false,Rat.add_zero,EdgeLaw.orient,ite_true,cli.1,f]

theorem marks_signed_tilt_correction
    (clean : R.clean (S.flagged C high ok))
    (L : RosterJointBook H n A b M V) (I : Input v)
    (Q : PathJointBook L I) (stock : 0<V.stock)
    (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (t0 : 0<b/2) (t1 : b/2≤1) (u1 : 1≤M+b/2)
    (src : Fin (S.trim C high ok).body.jobs.length→Option (Fin v))
    (laws : ∀ j,(B.cell j).source=Q.cutLaw I.positive t0 t1 u1 (src j))
    (good : ∀ t : Tip C,∀ x,L.allowed (src (S.locator C high ok t).1) x=true)
    (y : Fin v) :
    let J := S.preTiltParents C high ok B L I.positive b0 b1 m1 src
    B.pathDegreeCorrection (S.pathChanges C high ok clean B) y =
      ((tipList C).map fun t=>1+J.shifted I.shift t y).sum -
        (tipsDue C:Rat)*(2*anchorSum (BulkBoard.pathFlux (L.law none) I y))/(v:Rat) := by
  intro J
  let q := BulkBoard.pathFlux (L.law none) I y
  let f := 2*anchorSum q/(v:Rat)
  rw [S.path_degree_mark_roster C high ok B _ (S.pathChanges_canonical C high ok clean B)]
  change _ = ((tipList C).map fun t=>1+J.shifted I.shift t y).sum -
    (tipsDue C:Rat)*(2*anchorSum q)/(v:Rat)
  rw [show (tipsDue C:Rat)*(2*anchorSum q)/(v:Rat)=(tipsDue C:Rat)*f from Rat.mul_assoc ..,
    ←tip_count,←rat_sum_const,←rat_sum_map_sub]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  let a := (S.locator C high ok t).1
  let x := (R.origin a).up (S.locator C high ok t).2
  let p := (R.origin a).up (S.tip_parent C high ok t)
  have h (z : Fin v) :
      (B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y)=2*q z := by
    rw [laws]
    exact BulkBoard.path_flux_source L I stock Q (src a) y z t0 t1 u1 (good t)
  have e := RootedBulk.marginal_flux (B.cell a).source y q h false
  change (v:Rat)*((B.cell a).source.first y+(B.cell a).source.second y)=2*anchorSum q at e
  have c := congrArg (fun z : Rat=>z/(v:Rat)) e
  rw [Rat.mul_comm (v:Rat),Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr I.positive))] at c
  have pair := S.path_mark_complement C high ok B clean y t
  change (B.cell a).root.firstMass (B.cell a).trials y x+
      (B.cell a).root.firstMass (B.cell a).trials y p = _ at pair
  have z := S.pretilt_parent_shifted C high ok B L I Q b0 b1 m1 t0 t1 u1 src laws t (good t) y
  change J.shifted I.shift t y=(B.cell a).root.firstMass (B.cell a).trials y p at z
  change 1-(B.cell a).root.firstMass (B.cell a).trials y x=1+J.shifted I.shift t y-f
  change _=f at c
  rw [z,←c]
  grind

theorem marked_sources_open (L : RosterJointBook H n A b M V)
    (regular : L.RegularSources)
    (src : Fin (S.trim C high ok).body.jobs.length→Option (Fin v))
    (owned : ∀ j,src j=none ∨ ∃ h∈H,src j=some h.site ∧ h.guest=(B.job j).guest)
    (unexceptional : ∀ i,0<(C i).count→i∉L.badGuests) :
    ∀ t : Tip C,∀ x,L.allowed (src (S.locator C high ok t).1) x=true := by
  intro t x
  let a := (S.locator C high ok t).1
  have index := t.1.2.isLt
  have j : (B.job a).guest=t.1.1 := congrArg Sigma.fst (S.located C high ok t)
  have g : (B.job a).guest∉L.badGuests := j ▸ unexceptional t.1.1 (Nat.zero_lt_of_lt index)
  change L.allowed (src a) x=true
  rcases owned a with e|⟨h,hi,e,own⟩
  · rw [e]; exact L.normal_all x
  · rw [e]
    exact L.healthy regular hi (B.job a).guest own g x

end BHPT.AtomPrep.Parity.Program
