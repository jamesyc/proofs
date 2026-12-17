module
public import BHPT.SmallCoreExceptionalLightSourceNames

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs Assisted DiffuseOwner ExceptionalSelected ExceptionalSelected.Light RegularGreedy
open Regular.Layout.SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n R p : Nat} {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {T : Tree} {old : List (Fin T.order)} {base : PartialEmbedding T.graph Z.hostGraph old}
variable (date : HeavyOriginalDate T Z.hostGraph old base) (cell : Fin T.order→List (Fin (m+1+p)))
variable {E : List (Edge (m+1+p))} {Q W wBan : List (Fin (m+1+p))}
variable {C : (Z.chronologicalHeavyJob date cell).LightChoice Z E Q W [] wBan} (B : C.Payment)

theorem light_source_missed_price
    (oldW : ∀ u∈date.donors,base.image u∈W)
    (split : ∀ y∈W,y∉Q) (incl : ∀ u,cell u⊆Q)
    (x : Fin (m+1+p)) (eCap : Nat)
    (maxPrice : mass (Z.chronologicalHeavyJob date cell).originalSelected (tipCount T)≤eCap)
    (endPay : List (Edge (m+1+p))) (paid : E⊆endPay)
    (nd : (Z.internalDebits++endPay).Nodup) :
    let J := Z.chronologicalHeavyJob date cell
    let f := B.original.last.frame
    let ybill := prepay f W (childFee T J.root J.originalSelected)
    mass (B.missedSources Z x) (tipCount T)≤
      (if x∈J.fullLive.map f.image then eCap else 0)+
      mass (targetsInto (Z.internalDebits++endPay) W x) (forestLoad ybill ·) := by
  classical
  let J := Z.chronologicalHeavyJob date cell
  let f := B.original.last.frame
  let L := B.missedSources Z x
  let P := targetsInto (Z.internalDebits++endPay) W x
  let w := forestLoad (prepay f W (childFee T J.root J.originalSelected))
  change mass L (tipCount T)≤(if x∈J.fullLive.map f.image then eCap else 0)+mass P w
  by_cases used : x∈J.fullLive.map f.image
  · rw [ite_eq_left used]
    exact Nat.le_trans (mass_sub (B.missedSources_nd Z x) (List.nodup_append.mp J.marked).1
      (B.missedSources_sub Z x) _) (Nat.le_trans maxPrice (Nat.le_add_right _ _))
  · rw [ite_eq_right used,Nat.zero_add]
    have whereLost (s : Fin T.order) (sm : s∈L) :
        ∃ u∈T.coreLabels,T.graph.Adj u s ∧ T.graph.depth J.root u<T.graph.depth J.root s ∧ f.image u∈P := by
      obtain ⟨e,em,eq⟩ := List.mem_map.mp sm
      obtain ⟨em,p⟩ := List.mem_filter.mp em
      have h : x∈J.cell e.originalName ∧ x∉e.keys := of_decide_eq_true p
      obtain ⟨v,vsel,seen,lost⟩ := Z.light_actual_omission date cell B oldW split incl e em
      have el : e.originalName=v := seen _
      rw [el] at eq h
      subst s
      rcases lost x h.1 h.2 with same | ⟨u,um,adj,dep,real⟩
      · exact False.elim (used same)
      · refine ⟨u,um,adj,dep,target_iff.mpr ⟨?_,(target_iff.mp real).2⟩⟩
        obtain ⟨ce,rce,eq⟩ := List.mem_map.mp (target_iff.mp real).1
        have both := List.mem_append.mp (List.mem_filter.mp rce).1
        exact List.mem_map.mpr ⟨ce,both.elim (List.mem_append_left _) (fun rr=>List.mem_append_right _ (paid rr)),eq⟩
    have full : T.coreLabels⊆J.fullLive := fun u h=>J.fullCore.mem_iff.mpr h
    have sel : J.originalSelected⊆T.coreLabels := by
      intro u h
      apply J.fullCore.mem_iff.mp
      have ht : u∈J.todo.map Prod.fst := (roster_split J.todo u).mpr (.inl (J.selectedExact.symm ▸ h))
      exact List.mem_append_left _ (by simpa only [List.map_reverse,List.mem_reverse] using ht)
    obtain ⟨fees,read,cap⟩ := HeavyTrace.donor_omission_row f x (B.missedSources_nd Z x)
      (B.missedSources_sub Z x) full sel whereLost nd
    rw [read]
    exact DegreeLedger.sum_map_le P fees w (fun y ym=>cap y (target_iff.mp ym).2)

end BHPT.SmallCore.Regular.Layout
