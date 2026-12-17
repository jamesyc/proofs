module
public import BHPT.PathCaseFStep
public import BHPT.PathChestRun

@[expose] public section

/-! The literal F residual splits into the three exact active-index
stocks. This is a canonical partition of the actual simple graph,
not a choice of regular subgraphs. -/

namespace BHPT.PathCase.SideLayout
variable {n : Nat} (L : SideLayout n)

def induced (F : Graph (hostOrder n)) (m : Edge.Embedding n (hostOrder n)) : Graph n :=
  ⟨(Edge.complete n).filter (fun e => decide (Edge.map m e∈F.edges)),
    (Edge.complete_nodup _).filter _⟩

@[simp] theorem induced_mem (F : Graph (hostOrder n)) (m : Edge.Embedding n (hostOrder n)) (e : Edge n) :
    e∈(induced F m).edges ↔ Edge.map m e∈F.edges := by
  simp [induced,Edge.mem_complete]

def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).map (Prod.mk a)

@[simp] theorem mem_allPairs (e : Fin n × Fin n) : e∈allPairs n := by
  exact List.mem_flatMap.mpr ⟨e.1,List.mem_finRange _,List.mem_map.mpr ⟨e.2,List.mem_finRange _,Prod.eta _⟩⟩

theorem allPairs_nd (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun q e => q (congrArg Prod.snd e))
  · apply (List.nodup_finRange _).imp
    intro a b ne x hx y hy eq
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

def crossing (F : Graph (hostOrder n)) : List (Fin n × Fin n) :=
  (allPairs n).filter (fun e => decide (L.arc e∈F.edges))

@[simp] theorem crossing_mem (F : Graph (hostOrder n)) (e : Fin n × Fin n) :
    e∈L.crossing F ↔ L.arc e∈F.edges := by simp [crossing]

theorem crossing_nd (F : Graph (hostOrder n)) : (L.crossing F).Nodup :=
  (allPairs_nd n).filter _

private def Ends (e : Edge v) (a b : Fin v) := (e.low=a ∧ e.high=b) ∨ (e.low=b ∧ e.high=a)

private theorem ends_cases (e : Edge v) {a b c d : Fin v} (h : Ends e a b) (k : Ends e c d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold Ends at h k
  grind

private theorem mapEnds (A : Edge.Embedding a b) (e : Edge a) :
    Ends (Edge.map A e) (A.toFun e.low) (A.toFun e.high) := by
  unfold Ends Edge.map Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem arcEnds (p : Fin n × Fin n) :
    Ends (L.arc p) (L.left.toFun p.1) (L.right.toFun p.2) := by
  unfold Ends arc Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

private theorem induced_inj {A : Edge.Embedding a b} {e f : Edge a}
    (q : Edge.map A e=Edge.map A f) : e=f := by
  have e' := mapEnds A e
  rw [q] at e'
  rcases ends_cases _ e' (mapEnds A f) with h|h
  · exact Subtype.ext (Prod.ext (A.injective h.1 : e.low=f.low) (A.injective h.2 : e.high=f.high))
  · have u : e.low=f.high := A.injective h.1
    have w : e.high=f.low := A.injective h.2
    have f' := f.property
    have e' := e.property
    change f.low.val<f.high.val at f'
    change e.low.val<e.high.val at e'
    rw [u,w] at e'
    omega

theorem arc_injective {e f : Fin n × Fin n} (q : L.arc e=L.arc f) : e=f := by
  have e' := L.arcEnds e
  rw [q] at e'
  rcases ends_cases _ e' (L.arcEnds f) with h|h
  · exact Prod.ext (L.left.injective h.1 : e.1=f.1) (L.right.injective h.2 : e.2=f.2)
  · exact False.elim (L.separate _ _ h.1)

private theorem branches_nd (F : Graph (hostOrder n)) :
    (((induced F L.left).edges.map (Edge.map L.left) ++
      (induced F L.right).edges.map (Edge.map L.right)) ++ (L.crossing F).map L.arc).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,List.pairwise_map.mpr ((L.crossing_nd F).imp fun q e => q (L.arc_injective e)),?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ((induced F L.left).nodup.imp fun n e => n (induced_inj e)),
      List.pairwise_map.mpr ((induced F L.right).nodup.imp fun n e => n (induced_inj e)),?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have a := mapEnds L.left x
    rw [eq] at a
    rcases ends_cases _ a (mapEnds L.right y) with h|h
    · exact L.separate _ _ h.1
    · exact L.separate _ _ h.1
  · intro a ha b hb eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      have x' := mapEnds L.left x
      rw [eq] at x'
      rcases ends_cases _ x' (L.arcEnds p) with y|y
      · exact L.separate _ _ y.2
      · exact L.separate _ _ y.1
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      have x' := mapEnds L.right x
      rw [eq] at x'
      rcases ends_cases _ x' (L.arcEnds p) with y|y
      · exact L.separate _ _ y.1.symm
      · exact L.separate _ _ y.2.symm

private theorem mapped_from_full {e : Edge (hostOrder n)} (A : Edge.Embedding n (hostOrder n))
    {x y : Fin n} (a : A.toFun x=e.low) (b : A.toFun y=e.high) :
    ∃ f : Edge n,Edge.map A f=e := by
  have ne : x≠y := fun h => e.low_ne_high (a.symm.trans ((congrArg A.toFun h).trans b))
  refine ⟨Edge.ofDistinct x y ne,?_⟩
  rw [embedded_pair]
  simpa only [a,b] using Edge.canonical_low_high e

private theorem crossed_from_full {e : Edge (hostOrder n)} {x y : Fin n}
    (a : L.left.toFun x=e.low ∧ L.right.toFun y=e.high ∨
         L.left.toFun x=e.high ∧ L.right.toFun y=e.low) : L.arc (x,y)=e := by
  unfold arc
  rcases a with h|h
  · simpa only [h.1,h.2] using Edge.canonical_low_high e
  · simpa only [h.1,h.2] using Edge.canonical_high_low e

theorem actual_partition (F : Graph (hostOrder n))
    (active : ∀ e∈F.edges,e.low≠L.special ∧ e.high≠L.special) :
    (((induced F L.left).edges.map (Edge.map L.left) ++
      (induced F L.right).edges.map (Edge.map L.right)) ++ (L.crossing F).map L.arc).Perm F.edges := by
  apply (List.perm_ext_iff_of_nodup (L.branches_nd F) F.nodup).mpr
  intro e
  simp only [List.mem_append,List.mem_map,induced_mem,crossing_mem]
  constructor
  · rintro ((⟨f,h,rfl⟩|⟨f,h,rfl⟩)|⟨f,h,rfl⟩) <;> exact h
  · intro m
    have a := ((L.exhaustive e.low).resolve_left (active e m).1)
    have b := ((L.exhaustive e.high).resolve_left (active e m).2)
    rcases a with ⟨x,hx⟩|⟨x,hx⟩ <;> rcases b with ⟨y,hy⟩|⟨y,hy⟩
    · obtain ⟨f,h⟩ := mapped_from_full L.left hx hy
      exact .inl (.inl ⟨f,h.symm ▸ m,h⟩)
    · have q := L.crossed_from_full (.inl ⟨hx,hy⟩)
      exact .inr ⟨(x,y),q.symm ▸ m,q⟩
    · have q := L.crossed_from_full (.inr ⟨hy,hx⟩)
      exact .inr ⟨(y,x),q.symm ▸ m,q⟩
    · obtain ⟨f,h⟩ := mapped_from_full L.right hx hy
      exact .inl (.inr ⟨f,h.symm ▸ m,h⟩)

end BHPT.PathCase.SideLayout
