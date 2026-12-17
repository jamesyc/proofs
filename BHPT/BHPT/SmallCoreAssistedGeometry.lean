module
public import BHPT.SmallCoreAssistedOriginal
public import BHPT.SmallCoreAssistedProbeSelect

@[expose] public section

namespace BHPT.SmallCore.Assisted

open ForestRun

noncomputable def compatible (B : Graph w) (Q : List (Fin w)) (t : Test (Fin w)) : List (Fin w) := by
  classical
  exact Q.filter (fun o => decide (∀ z∈t.heads,B.Adj o z))

theorem mem_compatible {B : Graph w} {Q : List (Fin w)} {t : Test (Fin w)} {x : Fin w} :
    x∈compatible B Q t ↔ x∈Q ∧ ∀ z∈t.heads,B.Adj x z := by
  classical simp [compatible]

def incompat (used : List (Edge w)) (t : Test (Fin w)) : List (Fin w) :=
  t.heads++t.heads.flatMap (debitTargets used)

theorem compatible_avail {B : Graph w} {E : List (Edge w)} {Q : List (Fin w)}
    {t : Test (Fin w)} (inside : t.heads⊆Q)
    (full : ∀ x∈Q,∀ y∈Q,x≠y→B.Adj x y) :
    maskForest Q (incompat E t)⊆compatible (debitForest B E) Q t := by
  intro x xm
  obtain ⟨xQ,free⟩ := mem_maskForest.mp xm
  refine mem_compatible.mpr ⟨xQ,?_⟩
  intro y ym
  have dif : y≠x := fun eq => free (List.mem_append_left _ (eq ▸ ym))
  have adj := full x xQ y (inside ym) dif.symm
  have edge := Graph.mem_edge_of_adj dif.symm adj
  apply edge_from_both _ ((mem_debitForest).mpr ⟨edge,?_⟩)
    (ofDistinct_incident dif.symm) _ dif.symm
  · intro previous
    have hit := incident_target (E:=E) (x:=y) (y:=x) (List.mem_map.mpr
      ⟨Edge.ofDistinct x y dif.symm,previous,(Leaf.name_ofDistinct dif.symm).trans
        (Orientation.name_swap (x,y)).symm⟩)
    exact free (List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,ym,hit⟩))
  · have part := other_is_endpoint x (Edge.ofDistinct x y dif.symm)
    simpa only [other_ofDistinct dif.symm] using part

/-- Convert the genuine geometry at one reached draw into the 1/10 rate
used in the finite adaptive probability proof. Loss lists include the
actual target itself and exactly the prior incident paid edges. -/
theorem compatibility_rate {B : Graph w} {E : List (Edge w)} {Q Draw : List (Fin w)}
    {t : Test (Fin w)} (inside : t.heads⊆Q)
    (full : ∀ x∈Q,∀ y∈Q,x≠y→B.Adj x y)
    (dn : Draw.Nodup) (dpos : 0<Draw.length) (drawSub : Draw⊆Q)
    (large : Draw.length+10*(incompat E t).length≤10*Draw.length) :
    (1:Rat)/10≤forestHitMass Draw (compatible (debitForest B E) Q t) := by
  let K := Draw.filter (fun x => decide (x∈compatible (debitForest B E) Q t))
  have sub : maskForest Draw (incompat E t)⊆K := by
    intro x hx
    have h := mem_maskForest.mp hx
    have hm := compatible_avail inside full
      (mem_maskForest.mpr ⟨drawSub h.1,h.2⟩)
    exact List.mem_filter.mpr ⟨h.1,decide_eq_true hm⟩
  have count := maskForest_length (banned:=incompat E t) dn
  have dominate := (maskForest_nodup (banned:=incompat E t) dn).length_le_of_subset sub
  have fin : Draw.length≤10*K.length := by omega
  have cas := Rat.natCast_le_natCast.mpr fin
  rw [Rat.natCast_mul] at cas
  let d := (Draw.length:Rat)
  have dp : 0<d := Rat.natCast_pos.mpr dpos
  apply Rat.le_of_mul_le_mul_right _ dp
  have e : forestHitMass Draw (compatible (debitForest B E) Q t)*d=(K.length:Rat) := by
    change (K.length:Rat)/d*d=_
    exact Rat.div_mul_cancel (Rat.ne_of_gt dp)
  rw [e]
  have literal : (1:Rat)/10*d=d*(1/10:Rat) := Rat.mul_comm _ _
  rw [literal]
  change d≤10*(K.length:Rat) at cas
  grind

theorem targets_measured (E : List (Edge w)) (t : Test (Fin w)) :
    (incompat E t).length =
      t.heads.length+mass t.heads (fun x => (debitTargets E x).length) := by
  simp [incompat,mass,List.length_flatMap]

open Classical in
theorem hits_reading {H B : Graph w} {Q : List (Fin w)} (T : Tree) (old : List (Fin T.order)) (P : PartialEmbedding T.graph H old)
    (V : List (Fin T.order)) (h : (V.map P.image)⊆Q) (cap : Fin T.order→Nat) (t : Test (Fin w)) :
    weightedHits (compatible B Q t) (V.map cap) (V.map P.image) =
      mass V (fun u => if (∀ y∈t.heads,B.Adj (P.image u) y) then cap u else 0) := by
  induction V with
  | nil => rfl
  | cons u R ih =>
    have act : P.image u∈Q := h (List.mem_map.mpr ⟨u,List.mem_cons_self,rfl⟩)
    have no : P.image u∈compatible B Q t ↔ ∀ y∈t.heads,B.Adj (P.image u) y :=
      ⟨fun e => (mem_compatible.mp e).2,fun e => mem_compatible.mpr ⟨act,e⟩⟩
    have rest : (R.map P.image)⊆Q := fun x m => h (List.mem_cons_of_mem _ m)
    change (if P.image u∈compatible B Q t then cap u else 0)+
      weightedHits (compatible B Q t) (R.map cap) (R.map P.image) =
      (if (∀ y∈t.heads,B.Adj (P.image u) y) then cap u else 0)+
        mass R (fun v => if (∀ y∈t.heads,B.Adj (P.image v) y) then cap v else 0)
    have k := ih rest
    rw [k]
    by_cases fact : ∀ y∈t.heads,B.Adj (P.image u) y
    · rw [ite_eq_left fact,ite_eq_left (no.mpr fact)]
    · rw [ite_eq_right fact,ite_eq_right (fun a => fact (no.mp a))]

end BHPT.SmallCore.Assisted
