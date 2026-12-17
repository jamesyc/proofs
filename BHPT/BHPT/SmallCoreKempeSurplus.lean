module
public import BHPT.SmallCoreKempeBalance

@[expose] public section

namespace BHPT.SmallCore.Coloring

def colorCount (H : Graph w) (f : Edge w→Option (Fin k)) (c : Fin k) : Nat :=
  (colorGraph H f c).edges.length

noncomputable def componentRep (H : Graph w) (a : Fin w) : Fin w :=
  (component H a).head?.getD a

theorem component_rep_mem (H : Graph w) (a : Fin w) : componentRep H a∈component H a := by
  have ha : a∈component H a := mem_component.mpr (.same a)
  unfold componentRep
  cases eq : component H a with
  | nil => rw [eq] at ha; exact False.elim (List.not_mem_nil ha)
  | cons z A => exact List.mem_cons_self

theorem component_rep_eq {H : Graph w} {a b : Fin w} (hm : b∈component H a) :
    componentRep H a=componentRep H b := by
  have eq := component_eq hm
  unfold componentRep
  rw [←eq]
  cases q : component H a with
  | nil =>
    have fail : a∈component H a := mem_component.mpr (.same a)
    rw [q] at fail
    exact False.elim (List.not_mem_nil fail)
  | cons => rfl

theorem component_rep_self_iff {H : Graph w} {a r : Fin w} :
    componentRep H a=r ↔ componentRep H r=r ∧ a∈component H r := by
  constructor
  · intro eq
    have rm : r∈component H a := eq ▸ component_rep_mem H a
    have rah := mem_component.mpr (AtomPrep.PinMerge.connect_symm
      (fun e => H.adj_symm e) (mem_component.mp rm))
    exact ⟨(component_rep_eq rm).symm.trans eq,rah⟩
  · intro h
    exact (component_rep_eq h.2).symm.trans h.1

/-- Partition a finite edge inventory by the literal representative of
its low endpoint, rather than counting the same component repeatedly. -/
theorem fiber_total {α : Type} (L : List α) (f : α→Fin w) :
    ((List.finRange w).map (fun r => (L.filter (fun x => decide (f x=r))).length)).sum=L.length := by
  let S := fun r : Fin w => (L.filter (fun x => decide (f x=r))).length
  change (List.map S (List.finRange w)).sum=_
  induction L with
  | nil =>
    have hz : ((List.finRange w).map (fun _ => (0:Nat))).sum=0 := by
      simpa [mass] using (mass_const (List.finRange w) 0)
    simpa [S] using hz
  | cons e A ih =>
    let g := fun r : Fin w => (A.filter (fun x => decide (f x=r))).length
    let v := fun r : Fin w => if f e=r then 1 else 0
    have add (r : Fin w) :
        ((e::A).filter (fun x => decide (f x=r))).length=g r+v r := by
      by_cases eq : f e=r <;> simp [g,v,eq,Nat.add_comm]
    have all : ((List.finRange w).map (fun r => g r+v r)).sum= 
        ((List.finRange w).map g).sum+((List.finRange w).map v).sum := by
      generalize (List.finRange w)=Z
      induction Z with
      | nil => rfl
      | cons a Z ih =>
        simp only [List.map_cons,List.sum_cons] at *
        omega
    have one : ((List.finRange w).map v).sum=1 := by
      have pt := series_point (f e) 1
      simpa [Series,List.finRange,List.map_ofFn,Function.comp_def,v] using pt
    unfold S at ih ⊢
    change ((List.finRange w).map (fun r => g r)).sum=A.length at ih
    rw [List.map_congr_left (fun r _ => add r),all,one,ih,List.length_cons]

theorem color_rep_fiber (H : Graph w) (col : Edge w→Option (Fin k)) {a b c : Fin k}
    (hc : c=a ∨ c=b) (r : Fin w) :
    let G := kempeGraph H col a b
    let E := (colorGraph H col c).edges
    E.filter (fun e => decide (componentRep G e.low=r)) =
      if componentRep G r=r then ((colorGraph H col c).induce (component G r)).edges else [] := by
  classical
  let G := kempeGraph H col a b
  have live (e : Edge w) (he : e∈(colorGraph H col c).edges) :
      G.Adj e.low e.high := by
    obtain ⟨em,ec⟩ := List.mem_filter.mp he
    have equal : col e=some c := of_decide_eq_true ec
    have test : twoColors col a b e=true := decide_eq_true
      (hc.elim (fun h => .inl (h ▸ equal)) (fun h => .inr (h ▸ equal)))
    exact ⟨e,List.mem_filter.mpr ⟨em,test⟩,.inl ⟨rfl,rfl⟩⟩
  change _ = if componentRep G r=r then _ else _
  by_cases pure : componentRep G r=r
  · rw [ite_eq_left pure]
    unfold Graph.induce
    apply List.filter_congr
    intro e hm
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hit
      have v := (component_rep_self_iff.mp hit).2
      exact ⟨v,component_next v (live e hm)⟩
    · intro hu
      exact component_rep_self_iff.mpr ⟨pure,hu.1⟩
  · rw [ite_eq_right pure]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e em
    have test : componentRep G e.low=r := of_decide_eq_true (List.mem_filter.mp em).2
    exact pure (component_rep_self_iff.mp test).1

theorem surplus_component {H : Graph w} {col : Edge w→Option (Fin k)} {a b : Fin k}
    (surplus : colorCount H col b<colorCount H col a) :
    ∃ x : Fin w, let L := component (kempeGraph H col a b) x
      ((colorGraph H col b).induce L).edges.length<((colorGraph H col a).induce L).edges.length := by
  apply Classical.byContradiction
  intro no
  let G := kempeGraph H col a b
  let A := (colorGraph H col a).edges
  let B := (colorGraph H col b).edges
  let f := fun (e : Edge w) => componentRep G e.low
  have le (x : Fin w) :
      (A.filter (fun e => decide (f e=x))).length≤(B.filter (fun e => decide (f e=x))).length := by
    rw [color_rep_fiber H col (.inl rfl),color_rep_fiber H col (.inr rfl)]
    split
    · exact Nat.le_of_not_gt (fun h => no ⟨x,h⟩)
    · simp
  have cmp := DegreeLedger.sum_map_le (List.finRange w) _ _ (fun x _ => le x)
  rw [fiber_total A f,fiber_total B f] at cmp
  exact (Nat.not_lt_of_ge cmp) surplus

/-- A simultaneous exact split of one color into inside and outside the
chosen two-color component. -/
theorem split_count {α : Type} (L : List α) (A B : α→Bool) :
    (L.filter A).length=(L.filter (fun e => A e && B e)).length+
      (L.filter (fun e => A e && !B e)).length := by
  induction L with
  | nil => rfl
  | cons e E ih =>
    cases ae : A e <;> cases be : B e <;> simp [ae,be,ih] <;> omega

theorem colorCount_kempe_cut (H : Graph w) (col : Edge w→Option (Fin k))
    {a b : Fin k} (ne : a≠b) (r : Fin w) :
    let L := component (kempeGraph H col a b) r
    let A := ((colorGraph H col a).induce L).edges.length
    let B := ((colorGraph H col b).induce L).edges.length
    colorCount H col a+B=colorCount H (kempeSwap H col a b r) a+A ∧
      colorCount H col b+A=colorCount H (kempeSwap H col a b r) b+B := by
  let G := kempeGraph H col a b
  let L := component G r
  let sw := kempeSwap H col a b r
  let I (e : Edge w) : Bool := decide (e.low∈L)
  let U (f : Edge w→Option (Fin k)) (c : Fin k) (e : Edge w) : Bool := decide (f e=some c)
  have deg (c : Fin k) (hc : c=a ∨ c=b) :
      ((colorGraph H col c).induce L).edges =
        H.edges.filter (fun e => U col c e && I e) := by
    change List.filter (fun e : Edge w => decide (e.low∈L ∧ e.high∈L))
      (H.edges.filter (U col c)) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro e he
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff,U,I,decide_eq_true_eq]
    refine ⟨fun q => ⟨q.2,q.1.1⟩,fun h => ⟨⟨h.2,?_⟩,h.1⟩⟩
    have test : twoColors col a b e=true := decide_eq_true
      (hc.elim (fun j => .inl (j ▸ h.1)) (fun j => .inr (j ▸ h.1)))
    exact component_next h.2 ⟨e,List.mem_filter.mpr ⟨he,test⟩,.inl ⟨rfl,rfl⟩⟩
  have out (c : Fin k) :
      H.edges.filter (fun e => U sw c e && !I e) =
        H.edges.filter (fun e => U col c e && !I e) := by
    apply List.filter_congr
    intro e _
    by_cases h : e.low∈L <;> simp [U,I,h,sw,kempeSwap,L,G]
  have swapA (e : Edge w) : swapColor a b (col e)=some a ↔ col e=some b := by
    constructor
    · intro h
      have s := congrArg (swapColor a b) h
      rw [swapColor_involutive] at s
      simpa [swapColor] using s
    · intro h
      simp [h,swapColor,ne.symm]
  have swapB (e : Edge w) : swapColor a b (col e)=some b ↔ col e=some a := by
    constructor
    · intro h
      have s := congrArg (swapColor a b) h
      rw [swapColor_involutive] at s
      simpa [swapColor,ne.symm] using s
    · intro h
      simp [h,swapColor]
  have int (c d : Fin k) (eq : ∀ e,swapColor a b (col e)=some c↔col e=some d) :
      H.edges.filter (fun e => U sw c e && I e) =
        H.edges.filter (fun e => U col d e && I e) := by
    apply List.filter_congr
    intro e _
    by_cases hit : e.low∈L
    · simp only [U,I,hit,decide_true,Bool.and_true,sw,kempeSwap,L,G,ite_true]
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using eq e
    · simp [I,hit]
  have oldA := split_count H.edges (U col a) I
  have oldB := split_count H.edges (U col b) I
  have newA := split_count H.edges (U sw a) I
  have newB := split_count H.edges (U sw b) I
  rw [out a,int a b swapA,←deg b (.inr rfl)] at newA
  rw [out b,int b a swapB,←deg a (.inl rfl)] at newB
  rw [←deg a (.inl rfl)] at oldA
  rw [←deg b (.inr rfl)] at oldB
  change (H.edges.filter (U col a)).length+((colorGraph H col b).induce L).edges.length=
       (H.edges.filter (U sw a)).length+((colorGraph H col a).induce L).edges.length ∧
    (H.edges.filter (U col b)).length+((colorGraph H col a).induce L).edges.length=
       (H.edges.filter (U sw b)).length+((colorGraph H col b).induce L).edges.length
  omega

end BHPT.SmallCore.Coloring
