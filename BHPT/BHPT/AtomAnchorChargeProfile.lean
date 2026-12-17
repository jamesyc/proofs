module
public import BHPT.AtomAnchorGuardBudget

@[expose] public section

/-! Source credits are fixed before host labels are drawn.
Old sites supply link degrees only; each new site adds one
slot charge on top of its true link degree. -/
namespace BHPT.AtomPrep.FamilyAnchorState
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

def anchorCharge (D : AtomDecomposition F K) (i : Fin g) (a : Fin (F i).order) :=
  (D i).linkDegree a+(if a∈(D i).newOrder then 1 else 0)

def sourceRow (P : FamilyAnchorState D v O E) (i : Fin g) (x : Fin v) :=
  (((D i).placedIDs (P.A i).1).map (fun a => if x=P.label i a then anchorCharge D i a else 0)).sum

def sourceColumn (P : FamilyAnchorState D v O E) (x : Fin v) :=
  Series fun i => P.sourceRow i x

def exactCharges (P : FamilyAnchorState D v O E) : Prop :=
  ∀ x,labelMultiplicity P.S.charges x=P.sourceColumn x

theorem source_row_advance (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i j : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    (x : Fin v) (bill : charge=anchorCharge D i ((D i).current (P.A i).1 hk)) :
    (P.advance good i R).sourceRow j x=P.sourceRow j x+
      (if i=j then (if R.site=x then charge else 0) else 0) := by
  have depth := congrFun (P.slot_depth_step good i R) j
  by_cases g : i=j
  · subst j
    have next : ((P.advance good i R).A i).1=(P.A i).1+1 := by
      simpa only [SmallCore.bump,ite_true] using depth
    unfold sourceRow
    rw [next,(D i).placed_succ _ hk,List.map_append,List.sum_append]
    have fixed : (((D i).placedIDs (P.A i).1).map
        (fun a => if x=(P.advance good i R).label i a then anchorCharge D i a else 0)).sum =
        (((D i).placedIDs (P.A i).1).map
        (fun a => if x=P.label i a then anchorCharge D i a else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      have immutable := P.previous_label good i i R ha
      change (P.advance good i R).label i a=P.label i a at immutable
      rw [immutable]
    have fresh : (P.advance good i R).label i ((D i).current (P.A i).1 hk)=R.site := P.next_label good i R
    rw [fixed,List.map_singleton,List.sum_singleton,fresh,←bill]
    simp [eq_comm]
  · have d : ((P.advance good i R).A j).1=(P.A j).1 := by
      simpa only [SmallCore.bump,ite_eq_right g,Nat.add_zero] using depth
    unfold sourceRow
    rw [d,ite_eq_right g,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro a h
    have p := P.previous_label good i j R h
    change (P.advance good i R).label j a=P.label j a at p
    rw [p]

theorem source_column_advance (P : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    (x : Fin v) (bill : charge=anchorCharge D i ((D i).current (P.A i).1 hk)) :
    (P.advance good i R).sourceColumn x=P.sourceColumn x+(if R.site=x then charge else 0) := by
  unfold sourceColumn
  have e : (fun j => (P.advance good i R).sourceRow j x)=
      SmallCore.bump (fun j => P.sourceRow j x) i (if R.site=x then charge else 0) :=
    funext (fun j => P.source_row_advance good i j R x bill)
  rw [e,SmallCore.bump_total]

theorem exact_charges_advance (P : FamilyAnchorState D v O E) (good : D.Sound) (exactP : P.exactCharges)
    (i : Fin g) {tag : AnchorTags v g} {hk : (P.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (P.A i).2 P.S i tag hk (O i) E charge)
    (bill : charge=anchorCharge D i ((D i).current (P.A i).1 hk)) :
    (P.advance good i R).exactCharges := by
  intro x
  change labelMultiplicity R.nextStock.charges x=(P.advance good i R).sourceColumn x
  rw [R.charge_column,P.source_column_advance good i R x bill,exactP]

private theorem sum_filter_tax (L : List α) (test : α→Bool) (f : α→Nat) :
    ((L.filter test).map f).sum=(L.map (fun a => if test a then f a else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases b : test a <;> simp [b,ih]

theorem link_debit_le_profile (P : FamilyAnchorState D v O E) (good : D.Sound) (x : Fin v) :
    P.linkDebit x≤P.sourceColumn x := by
  unfold linkDebit sourceColumn
  apply series_le
  intro i
  let Q := D i
  let S := Q.placedIDs (P.A i).1
  let test (a : Fin (F i).order) := decide (a∈S)
  let f (a : Fin (F i).order) := if x=P.label i a then Q.linkDegree a else 0
  have incl : S.Sublist Q.anchors :=
    (List.Sublist.refl Q.old).append (List.take_sublist _ _)
  have perm : (Q.anchors.filter test).Perm S := by
    apply (List.perm_ext_iff_of_nodup ((good i).anchorsDistinct.filter _) ((good i).anchorsDistinct.sublist incl)).mpr
    intro a
    simp only [List.mem_filter,test,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨incl.subset m,m⟩⟩
  have form : (fun a => Q.linkDegree a*P.hostMark x i a)=(fun a => if test a then f a else 0) := by
    funext a
    unfold hostMark test f
    by_cases h : a∈(D i).placedIDs (P.A i).1 <;> by_cases e : x=P.label i a <;> simp [S,Q,h,e]
  rw [form,←sum_filter_tax,(perm.map f).sum_nat]
  apply DegreeLedger.sum_map_le
  intro a _
  unfold f anchorCharge
  split
  · exact Nat.le_add_right _ _
  · exact Nat.zero_le _

theorem LinkHistory.guard_degrees {P : FamilyAnchorState D v O E} {H : P.LinkHistory}
    (ok : H.Original) (good : D.Sound) (charges : P.exactCharges)
    (direct : P.S.liveDirect.Sublist P.S.allLinks) (x : Fin v) :
    (oldNeighbors P.S.allLinks x).length≤labelMultiplicity P.S.charges x ∧
    (oldNeighbors P.S.liveDirect x).length≤labelMultiplicity P.S.charges x := by
  rw [charges]
  have paid := P.link_debit_le_profile good x
  exact ⟨Nat.le_trans (H.prior_degree_debit ok good x) paid,Nat.le_trans (H.prior_direct_debit ok good direct x) paid⟩

end BHPT.AtomPrep.FamilyAnchorState
