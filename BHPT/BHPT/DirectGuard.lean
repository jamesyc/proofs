module
public import BHPT.DirectGroup

@[expose] public section

/-! A conditional upper bound need not charge a proximity event twice.
If the chosen child *could* occupy z, its actual guard already rules out
every short path from the guest and from the direct grandparents. For the
new parents keep the centred read only in that case. The mask is decided
before the parent draw, not by its outcome. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition
variable {g K v c r pair cap b d : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v} {i : Fin g} (H : BulkBoard R v c)

def quietAt (home : List (HubPlacement v g)) (r : Nat) (z : Fin v)
    (i : Fin g) (Y : Trace v) : Prop :=
  let G := hubIncidence (rosterHome home)
  (¬Within G (2*r) (.inr i) (.inl z)) ∧
  ∀ t∈Y,¬Within G (2*r) (.inl t) (.inl z)

noncomputable def watchAt (home : List (HubPlacement v g)) (r : Nat) (z : Fin v)
    (i : Fin g) (Y : Trace v) : Bool := by
  classical
  exact decide (quietAt home r z i Y)

noncomputable def watching (r : Nat) (z : Fin v) (i : Fin g) (Y : Trace v) : Bool :=
  watchAt H.bank.roster r z i Y

noncomputable def activeGuard (r : Nat) (z : Fin v)
    (label : (i : Fin g)→Fin (F i).order→Fin v) : Active F :=
  fun i y => if y∈(D i).newOrder then watching H r z i (directIndex D label i y) else true

theorem watch_extends {z : Fin v} {Y : Trace v}
    (h : FixedQueryGood H.geometry r i Y) (on : watching H r z i Y=true) :
    FixedQueryGood H.geometry r i (Y++[z]) := by
  classical
  have q : quietAt H.bank.roster r z i Y := of_decide_eq_true on
  exact fixed_spoke_extend (hub_incidence_symm _) h q.1 q.2

theorem active_at_parent (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    (z : Fin v) (hk : (A.cur.A i).1<(D i).newOrder.length) :
    activeGuard H r z Z.cur.label i ((D i).current (A.cur.A i).1 hk) =
      watching H r z i ((A.cur.A i).2.directLabels hk) := by
  rw [activeGuard,ite_eq_left (show (D i).current (A.cur.A i).1 hk∈(D i).newOrder from List.getElem_mem hk),direct_read _ hit i hk]

theorem active_if_possible (path : H.Rails r pair cap b d i)
    (ok : A.ShortReady H.bank.roster H.reach pair cap b)
    (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    {hk} (row : A.cur.AnchorRow i hk p) (z : Fin v) (pos : 0<row.mass z)
    {y} (m : y∈(D i).direct ((D i).current (A.cur.A i).1 hk)) :
    activeGuard H r z Z.cur.label i y=true := by
  classical
  rw [activeGuard]
  split
  · have h := (row.paid z pos).val.allowed
    rw [(row.paid z pos).property] at h
    obtain ⟨_,a,t,_⟩ := AnchorGuardStock.rules h
    rw [ok.2.2.2.1,ok.2.2.2.2.1] at a t
    unfold watching watchAt
    apply decide_eq_true
    refine ⟨fun e=> a (radius_widen path.radius e),?_⟩
    intro u mem near
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
    have member : q∈((D i).earlier ((D i).current (A.cur.A i).1 hk)).flatMap (D i).direct :=
      List.mem_flatMap.mpr ⟨y,List.mem_append_left _ m,mq⟩
    rw [BulkPulse.retained _ hit ((D i).direct_predecessors_of_predecessors_placed
      (good i) _ hk member)] at near
    exact t _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,member,rfl⟩))
      (radius_widen path.radius near)
  rfl

theorem masked_if_possible (path : H.Rails r pair cap b d i)
    (ok : A.ShortReady H.bank.roster H.reach pair cap b)
    (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    {hk} (row : A.cur.AnchorRow i hk p) (z : Fin v) (pos : 0<row.mass z)
    (f : SourceFare F) :
    maskedFare D row.tags z f Z.cur.label (activeGuard H r z Z.cur.label) i
        ((D i).current (A.cur.A i).1 hk)=
      row.tags.raw i ((A.cur.A i).2.directLabels hk) z*f i ((D i).current (A.cur.A i).1 hk) := by
  rw [maskedFare,baseFare,←direct_read N hit i hk,AnchorTags.raw,directIndex,List.map_map]
  have e (y) (m : y∈(D i).direct ((D i).current (A.cur.A i).1 hk)) :
      gate row.tags z (activeGuard H r z Z.cur.label i y) (Z.cur.label i y)=
        ((fun t=>row.tags.direct t z) ∘ Z.cur.label i) y := by
    rw [gate,ite_eq_left (active_if_possible H path ok _ hit row z pos m)];rfl
  rw [List.map_congr_left e]
  grind

theorem masked_nonneg {T : AnchorTags v g} (bound : T.Bounded C)
    (z : Fin v) (f : SourceFare F) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (vis : Active F) (x : Fin (F i).order) (f0 : 0≤f i x) :
    0≤maskedFare D T z f label vis i x := by
  refine Rat.mul_nonneg ?_ (Rat.mul_nonneg (Rat.mul_nonneg (bound.base z).1
    (bound.slot i z).1) f0)
  induction (D i).direct x with
  | nil => change (0:Rat)≤1; decide
  | cons y ys ih =>
    rw [List.map_cons,List.prod_cons]
    refine Rat.mul_nonneg ?_ ih
    unfold gate
    split
    · exact (bound.direct _ _).1
    decide
end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
