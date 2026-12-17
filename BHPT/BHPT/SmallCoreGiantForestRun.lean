module
public import BHPT.SmallCoreGiantForestSeedBook

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open SafePairs SafePairs.Native SafePairs.Native.NativeChoice

variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
variable {lo : ∀ e,0≤Z.terminalBase e} {hi : ∀ e,Z.terminalBase e≤1}
variable (C : (nativeShares (withoutCycle Z.l) Z.terminalBase lo hi).Choice)
variable {J : Family k}
  (fixed low : (i : Fin k) → List (Fin (J i).order))
  (start : (i : Fin k) → PartialEmbedding (J i).graph (Edge.graphComplete (m+1+p)) (fixed i))
  (base : List (Edge (m+1+p))) (threshold cut : Nat)

abbrev giantPaid (L : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start)) :=
  base++L.flatMap (fun r => r.2.paid)

abbrev giantCharges (L : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start)) :=
  L.reverse.flatMap (fun r => r.2.charges)

structure GiantForestState (bin : Fin k→Fin (m+1+p)) (P : List (Fin (m+1+p)))
    (done : List (Fin k)) where
  history : GiantForestTrace (Z:=Z) (C:=C) (fixed:=fixed) (low:=low) (start:=start)
  keys : history.map (fun r => r.1)=done
  reservedFree : ∀ row∈history,∀ a∈row.2.labels,a∉P
  sameBinDisjoint : history.Pairwise (fun a b => bin a.1=bin b.1 →
    ∀ x∈a.2.labels,x∉b.2.labels)
  unique : (Z.giantPaid C fixed low start base history).Nodup
  safe : Z.CrossDebitSafe C (Z.giantPaid C fixed low start base history)
  charged : ∀ x,forestLoad (Z.giantCharges C fixed low start history) x≤threshold+cut
  damage : ∀ x∈Z.regLabels,
    (Z.priorSafeDamage C _ unique).degree x≤forestLoad (Z.giantCharges C fixed low start history) x

private theorem giant_damage_append (old next : List (Edge (m+1+p))) (nO : old.Nodup)
    (nN : next.Nodup) (nB : (old++next).Nodup) (x : Fin (m+1+p)) :
    (Z.priorSafeDamage C (old++next) nB).degree x≤
      (Z.priorSafeDamage C old nO).degree x+(Graph.mk next nN).degree x := by
  unfold priorSafeDamage Graph.degree
  simp only [List.filter_append,List.length_append]
  exact Nat.add_le_add_left (List.Sublist.filter (Graph.incident x) (List.filter_sublist (l:=next))).length_le _

private theorem giant_safe_append (old next : List (Edge (m+1+p)))
    (o : Z.CrossDebitSafe C old) (q : Z.CrossDebitSafe C next) :
    Z.CrossDebitSafe C (old++next) := by
  intro i j u v hm
  rw [List.map_append,List.mem_append] at hm
  exact hm.elim (o i j u v) (q i j u v)

variable {Z C fixed low start base threshold cut}

set_option maxHeartbeats 1000000 in
/-- One ordinary-stock giant advance, with contacts derived from all
actual earlier giant payments. The roster's room test charges actual
previous blacklists and occupancy, not a separately postulated graph. -/
theorem GiantForestState.advance {done : List (Fin k)}
    {bin : Fin k→Fin (m+1+p)} {P : List (Fin (m+1+p))}
    (S : Z.GiantForestState C fixed low start base threshold cut bin P done)
    (i : Fin k) (fresh : i∉done) (root : Fin (J i).order)
    (nd : (low i++fixed i).Nodup)
    (seedFringe : ∀ v∈fixed i,(start i).image v∈Z.fringeLabels)
    (seedSep : ∀ j, j≠i → ∀ v∈fixed i,∀ u∈fixed j,
      (start i).image v=(start j).image u → bin j=bin i)
    (baseFresh : ∀ x∈Z.regLabels,∀ v∈fixed i,
      Orientation.name (x,(start i).image v)∉base.map Subtype.val)
    (size : ∀ v∈low i,(J i).graph.degree v≤cut)
    (many : 100000≤Z.l) (host : m+1+p=2*n+1) (thin : 100*Z.fringeLabels.length≤n)
    (room : (low i).length+P.length+(giantBinBlacklist bin i S.history).length+
      (busyForest (Z.giantCharges C fixed low start S.history) threshold).length+(threshold+cut)≤n) :
    Nonempty (Z.GiantForestState C fixed low start base threshold cut bin P (done++[i])) := by
  let B := P++giantBinBlacklist bin i S.history
  let A := Z.giantCharges C fixed low start S.history
  let E := Z.giantPaid C fixed low start base S.history
  have freeFixed : ∀ v∈fixed i,(start i).image v∉Z.regLabels := by
    intro v vf m
    obtain ⟨j,_,u,eq⟩ := Z.block_labels_mem.mp m
    exact Z.reg_addr_fringe j u (eq.symm ▸ seedFringe v vf)
  have freeIndex : ∀ row∈S.history,row.1≠i := by
    intro r rm eq
    exact fresh (S.keys ▸ List.mem_map.mpr ⟨r,rm,eq⟩)
  have room' : (low i).length+B.length+(busyForest A threshold).length+(threshold+cut)≤n := by
    change (low i).length+(P++giantBinBlacklist bin i S.history).length+
      (busyForest (Z.giantCharges C fixed low start S.history) threshold).length+(threshold+cut)≤_
    rw [List.length_append]
    omega
  obtain ⟨paid⟩ := Z.install_low_giant C E S.unique (J i) (start i) A B threshold cut root nd
    seedFringe size S.charged many host thin (threshold+cut)
    (fun j u => Nat.le_trans (S.damage _ (Z.block_labels_mem.mpr ⟨j,List.mem_finRange _,u,rfl⟩)) (S.charged _))
    room' (fun _ _ y yf _ x xr xFree _ =>
      giant_trace_attach bin i S.history base freeIndex seedSep freeFixed baseFresh xr
      (fun m => xFree (List.mem_append_right _ m)) yf)
  let Q : Z.GiantForestRow C fixed low start i :=
    ⟨_,paid.map,paid.stable,(fun v vm => (paid.legal v vm).1),paid.safe,paid.degreeCharge⟩
  let next := S.history++[⟨i,Q⟩]
  have edges : Z.giantPaid C fixed low start base next=E++Q.paid := by
    simp [next,E,List.flatMap_append,List.append_assoc]
  have charges : Z.giantCharges C fixed low start next=Q.charges++A := by
    dsimp only [next,giantCharges]
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,List.flatMap_cons]
  have ndNext : (Z.giantPaid C fixed low start base next).Nodup := edges ▸ paid.new_nodup S.unique
  refine ⟨⟨next,by simp [next,S.keys],?_,?_,ndNext,?_,?_,?_⟩⟩
  · intro row rowM x xM xP
    rcases List.mem_append.mp rowM with fromOld|fromNew
    · exact S.reservedFree row fromOld x xM xP
    · have eq := List.mem_singleton.mp fromNew
      subst row
      obtain ⟨v,vm,xe⟩ := List.mem_map.mp xM
      exact (paid.legal v vm).2.1 (List.mem_append_left _ (xe.symm ▸ xP))
  · apply List.pairwise_append.mpr
    refine ⟨S.sameBinDisjoint,List.pairwise_singleton _ _,?_⟩
    intro oldRow oldM newRow newM binEq x xOld xNew
    have eq := List.mem_singleton.mp newM
    subst newRow
    obtain ⟨v,vm,xe⟩ := List.mem_map.mp xNew
    have blocked : x∈giantBinBlacklist bin i S.history := List.mem_flatMap.mpr
      ⟨oldRow,List.mem_filter.mpr ⟨oldM,decide_eq_true binEq⟩,xOld⟩
    exact (paid.legal v vm).2.1 (List.mem_append_right _ (xe.symm ▸ blocked))
  · rw [edges]; exact Z.giant_safe_append C _ _ S.safe Q.safe
  · rw [charges]; exact paid.charged
  · intro x xr
    rw [charges,forest_charge_append]
    have carry := Z.giant_damage_append C E Q.paid S.unique (Q.embedding.payment_nodup _) (paid.new_nodup S.unique) x
    have transfer : (Z.priorSafeDamage C (Z.giantPaid C fixed low start base next) ndNext).degree x=
        (Z.priorSafeDamage C (E++Q.paid) (paid.new_nodup S.unique)).degree x := by
      simp only [priorSafeDamage,Graph.degree,edges]
    rw [transfer]
    have oldBound : (Z.priorSafeDamage C E S.unique).degree x≤forestLoad A x := S.damage x xr
    have newBound := Q.degree x xr
    change (Graph.mk Q.paid (Q.embedding.payment_nodup _)).degree x≤forestLoad Q.charges x at newBound
    rw [Nat.add_comm (forestLoad Q.charges x)]
    exact Nat.le_trans carry (Nat.add_le_add oldBound newBound)

end BHPT.SmallCore.Regular.Layout
