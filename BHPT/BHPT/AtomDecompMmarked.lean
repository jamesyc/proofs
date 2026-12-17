module
public import BHPT.AtomDecompMpay
public import BHPT.AtomDecompIpaid

@[expose] public section

/-! Transport ordinary marks and their exact measured sums. This also
specifies the only cells that can take a marked last transition. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Decomp
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K} (R : D.Expansion)
    {label : (i : Fin g)→Fin (F i).order→Fin v} {slotOK : Fin g→Fin v→Bool}
    {edgeOK : Edge v→Bool}

noncomputable def mark (m : BulkMark (D.native label slotOK edgeOK)) :
    BulkMark (R.table label slotOK edgeOK) :=
  fun a x => m a ((R.origin a).down x)

theorem mark_up (m : BulkMark (D.native label slotOK edgeOK)) (a t) :
    R.mark m a ((R.origin a).up t)=m a t := by
  exact congrArg (m a) ((R.origin a).down_up t)

theorem tuple_mark {a : AtomChoice (R.table label slotOK edgeOK)}
    (m : BulkMark (D.native label slotOK edgeOK)) (i y) :
    tupleMark m i y (R.toNative a) ↔ tupleMark (R.mark m) i y a := by
  constructor
  · rintro ⟨g,t,u,e⟩
    exact ⟨g,(R.origin a.1).up t,(R.mark_up m a.1 t).trans u,
      ((R.origin a.1).decode_free a.2 t).symm.trans e⟩
  · rintro ⟨g,t,u,e⟩
    exact ⟨g,(R.origin a.1).down t,u,((R.origin a.1).encode_free a.2 t).trans e⟩

theorem score_mark (m : BulkMark (D.native label slotOK edgeOK))
    (i y) (a : AtomChoice (R.table label slotOK edgeOK)) :
    markedSlot m i y (R.toNative a)=markedSlot (R.mark m) i y a := by
  classical
  unfold markedSlot
  exact ite_congr (propext (R.tuple_mark m i y)) (fun _ => rfl) (fun _ => rfl)

variable (Q : PaidOrdinaryAtoms (R.table label slotOK edgeOK))

theorem measured (m : BulkMark (D.native label slotOK edgeOK)) (i y) :
    (Q.choices.map (markedSlot (R.mark m) i y)).sum =
    ((R.pay Q).choices.map (markedSlot m i y)).sum := by
  change _=((Q.choices.map R.toNative).map _).sum
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun a _ => (R.score_mark m i y a).symm))

theorem paid_mark (m : BulkMark (D.native label slotOK edgeOK)) (i y) :
    paidMark Q (R.mark m) i y ↔ paidMark (R.pay Q) m i y := by
  rw [paidMark_iff,paidMark_iff]
  constructor
  · rintro ⟨a,m₁,b⟩
    exact ⟨R.toNative a,List.mem_map.mpr ⟨_,m₁,rfl⟩,(R.tuple_mark m i y).mpr b⟩
  · rintro ⟨a,m₁,b⟩
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m₁
    exact ⟨x,h,(R.tuple_mark m i y).mp b⟩

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase
variable {g K w l n : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder n)) {B : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans B) (high : 2≤baseCut w K (hostOrder n)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder n))

noncomputable def watcher :
    BulkMark ((S.expand C high ok).table I.label I.slotOK I.edgeOK) :=
  (S.expand C high ok).mark (S.mark C high ok I)

variable (Q : PaidOrdinaryAtoms ((S.expand C high ok).table I.label I.slotOK I.edgeOK))

theorem watch_sum (i : Fin g) (y : Fin (hostOrder n)) :
    (Q.choices.map (markedSlot (S.watcher C high ok I) i y)).sum =
      if (i,y)∈S.registered C high ok I ((S.expand C high ok).pay Q) then 1 else 0 :=
  ((S.expand C high ok).measured Q (S.mark C high ok I) i y).trans
    (S.actual_marked_sum C high ok I _ i y)

theorem watch_exact (i y) :
    paidMark Q (S.watcher C high ok I) i y ↔
      (i,y)∈S.registered C high ok I ((S.expand C high ok).pay Q) :=
  ((S.expand C high ok).paid_mark Q (S.mark C high ok I) i y).trans
    (S.registered_mark C high ok I _ i y).symm

theorem watch_pair (t : Ticket C) :
    let R := S.expand C high ok
    let a := S.locator C high ok (t,false)
    let b := S.locator C high ok (t,true)
    a.1≠b.1 ∧
      S.slot C high ok I (R.pay Q) (t,false) =
        (t.1,(Q.pick a.1).atFree ((R.origin a.1).up a.2)) ∧
      S.slot C high ok I (R.pay Q) (t,true) =
        (t.1,(Q.pick b.1).atFree ((R.origin b.1).up b.2)) := by
  dsimp only
  refine ⟨S.split_jobs C high ok t,?_,?_⟩
  · exact (S.slot_exact C high ok I ((S.expand C high ok).pay Q) _).trans
      (Prod.ext (S.tip_guest C high ok I _) ((S.expand C high ok).actual Q _ _))
  · exact (S.slot_exact C high ok I ((S.expand C high ok).pay Q) _).trans
      (Prod.ext (S.tip_guest C high ok I _) ((S.expand C high ok).actual Q _ _))

end BHPT.AtomPrep.Parity.Program
