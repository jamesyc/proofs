module
public import BHPT.SmallCoreSpecialLeafStages
public import BHPT.LeafResidualCount

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf
open Assisted
variable {F : Family g} {v : Nat}
  (P : Frames F (Edge.graphComplete v))

def headLoss (R L : List (Fin v)) : Nat :=
  (L.filter (fun x => decide (x∈R))).length

theorem stage_list_lower (E : List (Edge v)) (nd : E.Nodup)
    (old : List (Receipt P)) (R : List (Fin v)) (rn : R.Nodup)
    (L : List (Fin (tape P).length)) (i : Fin L.length) :
    R.length≤(stageAllowed P E old R L i).length+
      (targetsInto E R ((StageCopies P L).right i)).length+
      headLoss R (placedTargets P ((StageCopies P L).left i))+
      headLoss R (rowTargets P old ((StageCopies P L).left i)) := by
  let tails := liveHeads E R ((StageCopies P L).right i)
  let block := placedTargets P ((StageCopies P L).left i)++rowTargets P old ((StageCopies P L).left i)
  let obs := block.filter (fun x => decide (x∈R))
  have eq : Hall.without tails obs=stageAllowed P E old R L i := by
    unfold stageAllowed Hall.without
    change tails.filter _=tails.filter _
    apply List.filter_congr
    intro x xm
    have h := (Hall.mem_without.mp xm).1
    simp [obs,h,block]
  have bound := mask_length tails obs (Hall.without_nodup rn)
  change tails.length≤(Hall.without tails obs).length+obs.length at bound
  rw [eq] at bound
  have count := live_heads_length E R ((StageCopies P L).right i) nd rn
  change tails.length+(targetsInto E R ((StageCopies P L).right i)).length=R.length at count
  have loss : obs.length=headLoss R (placedTargets P ((StageCopies P L).left i))+
      headLoss R (rowTargets P old ((StageCopies P L).left i)) := by
    simp [obs,block,headLoss,List.filter_append]
  omega

/-- Exact original special-leaf stock at a chronology boundary. The
host ledger may also carry paid edges of other types; it contains
all of these particular receipts, without changing their true IDs. -/
structure StageStock (E : List (Edge v)) (rows : List (Receipt P)) : Prop where
  hostND : E.Nodup
  IDs : (rows.map Prod.fst).Nodup
  heads : ∀ a∈rows,∀ b∈rows,(copies P).left a.1=(copies P).left b.1→a.2=b.2→a=b
  names : (rows.map (receiptName P)).Nodup
  booked : ∀ a∈rows,receiptName P a∈E.map Subtype.val
  placedFree : ∀ a∈rows,a.2∉placedTargets P ((copies P).left a.1)
  physical : ∀ a∈rows,(Edge.graphComplete v).Adj (tailOf P a.1) a.2

theorem StageStock.finish {E : List (Edge v)} {rows : List (Receipt P)}
    (A : StageStock P E rows)
    (all : ∀ i : Fin (tape P).length,i∈rows.map Prod.fst) :
    ∃ X : ExactReceipts P (Edge.graphComplete v),X.rows=rows := by
  refine ⟨⟨rows,(List.perm_ext_iff_of_nodup A.IDs (List.nodup_finRange _)).mpr
      (fun x => ⟨fun _ => List.mem_finRange _,fun _ => all x⟩),
    A.physical,A.heads,A.names,?_⟩,rfl⟩
  intro a ar y ym e
  exact A.placedFree a ar (List.mem_map.mpr ⟨y,ym,e.symm⟩)

/-- Once every original ticket has been paid, recover every full
guest embedding and count exactly the physical edges of these
guests. The bigger host ledger may also cover other guest groups. -/
theorem StageStock.graft_all {E : List (Edge v)} {rows : List (Receipt P)}
    (A : StageStock P E rows) (all : ∀ i : Fin (tape P).length,i∈rows.map Prod.fst) :
    ∃ emb : (i : Fin g)→Edge.Embedding (F i).order v,
      (∀ i x,x∈(P i).live→(emb i).toFun x=(P i).placed.image x) ∧
      ((Leaf.occurrences F).map (fun a => (Edge.map (emb a.1) a.2).val)).Perm
        (oldNames P++rows.map (receiptName P)) ∧
      (oldNames P).length+rows.length=totalEdges F := by
  obtain ⟨X,exactRows⟩ := A.finish P all
  obtain ⟨emb,placed,names⟩ := X.exact_embeddings (fun _ x => x)
  rw [exactRows] at names
  have count := names.length_eq
  rw [List.length_map,Leaf.occurrences_length,List.length_append,List.length_map] at count
  exact ⟨emb,placed,names,count.symm⟩

theorem StageStock.add_raw {E : List (Edge v)} {rows : List (Receipt P)}
    (A : StageStock P E rows) (more : List (Receipt P)) (added : List (Edge v))
    (hostND : (E++added).Nodup) (IDs : ((rows++more).map Prod.fst).Nodup)
    (nameEq : added.map Subtype.val=more.map (receiptName P))
    (noHead : ∀ a∈more,a.2∉placedTargets P ((copies P).left a.1) ∧
      a.2∉rowTargets P rows ((copies P).left a.1))
    (unique : ∀ a∈more,∀ b∈more,(copies P).left a.1=(copies P).left b.1→a.2=b.2→a=b)
    (adj : ∀ a∈more,(Edge.graphComplete v).Adj (tailOf P a.1) a.2) :
    StageStock P (E++added) (rows++more) := by
  have paidNames : (E.map Subtype.val++more.map (receiptName P)).Nodup := by
    rw [←nameEq,←List.map_append]
    exact List.Pairwise.map _ (fun _ _ a b => a (Subtype.ext b)) hostND
  refine ⟨hostND,IDs,?_,?_,?_,?_,?_⟩
  · intro a am b bm le head
    rcases List.mem_append.mp am with am|am <;> rcases List.mem_append.mp bm with bm|bm
    · exact A.heads a am b bm le head
    · exact False.elim ((noHead b bm).2 (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨am,decide_eq_true le⟩,head⟩))
    · exact False.elim ((noHead a am).2 (List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨bm,decide_eq_true le.symm⟩,head.symm⟩))
    · exact unique a am b bm le head
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨A.names,(List.nodup_append.mp paidNames).2.1,?_⟩
    intro a am b bm eq
    obtain ⟨r,rm,rn⟩ := List.mem_map.mp am
    exact (List.nodup_append.mp paidNames).2.2 a (rn ▸ A.booked r rm) b bm eq
  · intro a am
    rw [List.map_append]
    rcases List.mem_append.mp am with left|right
    · exact List.mem_append_left _ (A.booked a left)
    · rw [nameEq]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨a,right,rfl⟩)
  · intro a am
    exact (List.mem_append.mp am).elim (A.placedFree a) (fun h => (noHead a h).1)
  · intro a am
    exact (List.mem_append.mp am).elim (A.physical a) (adj a)

/-- Replay one real Galvin stage; its next stock follows from the
old stock and the true physical/name choice, not from assigned
guest head counts. The same theorem serves both the small-demand
and large-demand stages. -/
theorem StageStock.pay {E : List (Edge v)} {rows : List (Receipt P)}
    (A : StageStock P E rows) (S R : List (Fin v)) (apart : ∀ x∈R,x∉S) (rn : R.Nodup)
    (L : List (Fin (tape P).length)) (ln : L.Nodup)
    (fresh : ∀ e∈L,e∉rows.map Prod.fst)
    (tail : ∀ e,(StageCopies P L).right e∈S) (k : Nat)
    (guestBand : ∀ i,(StageCopies P L).leftDegree i≤k)
    (tailBand : ∀ x,(StageCopies P L).rightDegree x≤k)
    (fits : ∀ e,k+(targetsInto E R ((StageCopies P L).right e)).length+
        headLoss R (placedTargets P ((StageCopies P L).left e))+
        headLoss R (rowTargets P rows ((StageCopies P L).left e))≤R.length) :
    ∃ B : (StageCopies P L).LeafBill (debitForest (Edge.graphComplete v) E) (stageAllowed P E rows R L),
      let more := (List.finRange L.length).map (fun e => (L.get e,B.head e))
      more.map Prod.fst=L ∧ StageStock P (E++B.spent) (rows++more) ∧
      ∀ e∈B.spent,e.low∈S ∨ e.high∈S := by
  have lists (i : Fin L.length) : k≤(stageAllowed P E rows R L i).length := by
    have h := fits i
    have low := stage_list_lower P E A.hostND rows R rn L i
    omega
  obtain ⟨B,ids,uid,hostND,away,unique,names,dir⟩ := pay_special_stage P E A.hostND
    rows A.IDs S R apart rn L ln fresh tail k guestBand tailBand lists
  let more := (List.finRange L.length).map (fun e => (L.get e,B.head e))
  have adj (a : Receipt P) (am : a∈more) : (Edge.graphComplete v).Adj (tailOf P a.1) a.2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp am
    exact Graph.adj_complete.mpr ((debitForest (Edge.graphComplete v) E).adj_ne (B.adjacent i))
  exact ⟨B,ids,A.add_raw P more B.spent hostND uid names (fun a am => (away a am).2) unique adj,dir⟩

end BHPT.SmallCore.MultiLeaf
