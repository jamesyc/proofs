module
public import BHPT.AtomBulkFinishSeed
public import BHPT.AtomAnchorJointRun

@[expose] public section

/-! # On-line evaluation of a static source card
The final paid image is not available at a reveal.  The only
dependence on other images in a card is through the original
direct predecessors, whose already paid names never change.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}


namespace BulkPulse

theorem retained (L : NativeAnchorRun good p A W) (hit : L.Reaches Z tr)
    {z} (h : z∈(D i).placedIDs (A.cur.A i).1) :
    Z.cur.label i z=A.cur.label i z := by
  induction L generalizing tr with
  | finish Q _ =>
    cases tr with
    | nil => rw [show Z=Q from hit]
    | cons _ _ => exact False.elim hit
  | draw Q j W hk row next ih =>
    cases tr with
    | nil => exact False.elim hit
    | cons u t =>
      obtain ⟨pos,rest⟩ := hit
      have guard := Q.cur.previously_placed good j i (row.paid u pos).val h
      exact (ih u pos rest guard).trans (Q.cur.previous_label good j i (row.paid u pos).val h)

theorem written {hk} (row : A.cur.AnchorRow i hk p) {u} (pos : 0<row.mass u)
    (L : NativeAnchorRun good p (A.next good i row u pos) W)
    (hit : L.Reaches Z tr) :
    Z.cur.label i ((D i).current (A.cur.A i).1 hk)=u := by
  have n : ((A.next good i row u pos).cur.A i).1=(A.cur.A i).1+1 := by
    simpa only [SmallCore.bump,ite_true] using!
      congrFun (A.cur.slot_depth_step good i (row.paid u pos).val) i
  refine (retained L hit ?_).trans (A.next_image good i row u pos)
  rw [n,(D i).placed_succ _ hk]
  exact List.mem_append_right _ (List.mem_singleton_self _)

variable (P : BulkPulse D i v)

theorem causal (L : NativeAnchorRun good p A W) (hit : L.Reaches Z tr)
    (h : (A.cur.A i).1<(D i).newOrder.length) (u) :
    P.read (Z.cur.label i) ((D i).current (A.cur.A i).1 h) u =
    P.read (A.cur.label i) ((D i).current (A.cur.A i).1 h) u := by
  have same : (((D i).direct ((D i).current (A.cur.A i).1 h)).map (Z.cur.label i))=
      (((D i).direct ((D i).current (A.cur.A i).1 h)).map (A.cur.label i)) :=
    List.map_congr_left fun _ m => retained L hit
      ((D i).all_earlier_placed (good i) _ h (List.mem_append_left _ m))
  unfold read
  rw [same]

noncomputable def entry : RawValue D v O E := fun Q j u =>
  if j=i then
    if h : (Q.cur.A i).1<(D i).newOrder.length then
      P.read (Q.cur.label i) ((D i).current (Q.cur.A i).1 h) u
    else 0
  else 0

noncomputable def invoice (A Z : NativeAnchorState D v O E) : Rat :=
  (((D i).newOrder.drop (A.cur.A i).1).map fun t =>
    P.read (Z.cur.label i) t (Z.cur.label i t)).sum

theorem invoice_draw {j hk} (row : A.cur.AnchorRow j hk p)
    (next : ∀ u,∀ h : 0<row.mass u,NativeAnchorRun good p (A.next good j row u h) W)
    {u} (pos : 0<row.mass u) (hit : (next u pos).Reaches Z tr) :
    P.invoice A Z=P.entry A j u+P.invoice (A.next good j row u pos) Z := by
  have depth := congrFun (A.cur.slot_depth_step good j (row.paid u pos).val) i
  unfold invoice entry
  by_cases e : j=i
  · subst j
    have n : ((A.next good i row u pos).cur.A i).1=(A.cur.A i).1+1 := by
      simpa only [SmallCore.bump,ite_true] using! depth
    have through : (NativeAnchorRun.draw A i W hk row next).Reaches Z (u::tr) :=
      ⟨pos,hit⟩
    rw [List.drop_eq_getElem_cons hk,n,List.map_cons,List.sum_cons,
      ite_eq_left rfl,dite_eq_left hk]
    apply congrArg (· + _)
    change P.read _ ((D i).current _ hk) (Z.cur.label i ((D i).current _ hk))=_
    rw [written row pos (next u pos) hit,P.causal _ through hk]
  have n : ((A.next good j row u pos).cur.A i).1=(A.cur.A i).1 := by
    simpa only [SmallCore.bump,e,ite_false,Nat.add_zero] using! depth
  rw [ite_eq_right e,n,Rat.zero_add]

/-- Actual entered means, with zero continuation at impossible branches.
No means or predictions are conditioned on a successful terminal event. -/
noncomputable def compensator :
    ∀ {A : NativeAnchorState D v O E} {W : List (Fin g)}, NativeAnchorRun good p A W→Trace v→Rat
  | _,_,.finish _ _,_ => 0
  | _,_,.draw _ _ _ _ _ _,[] => 0
  | _,_,.draw A j _ _ row next,u::t =>
      if h : 0<row.mass u then rowMean row (P.entry A j)+compensator (next u h) t else 0

theorem invoice_eq (L : NativeAnchorRun good p A W) (hit : L.Reaches Z tr) (r : Rat) :
    rawResidual (fun Q j u => r*P.entry Q j u) L tr =
      r*(P.invoice A Z-P.compensator L tr) := by
  induction L generalizing tr with
  | finish Q done =>
    simp only [rawResidual,compensator,invoice,done i,List.drop_length,
      List.map_nil,List.sum_nil,Rat.sub_self,Rat.mul_zero]
  | draw Q j W hk row next ih =>
    cases tr with
    | nil => exact False.elim hit
    | cons u t =>
      obtain ⟨pos,rest⟩ := hit
      rw [rawResidual,dite_eq_left pos,compensator,dite_eq_left pos,
        ih u pos rest,P.invoice_draw row next pos rest]
      have a : rowMean row (fun x => r * P.entry Q j x) = r * rowMean row (P.entry Q j) :=
        reveal_average_scale _ _ _ _
      rw [a]
      grind

end BulkPulse
end BHPT.AtomPrep.PinMerge
