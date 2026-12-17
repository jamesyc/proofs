module
public import BHPT.SmallCorePay
public import BHPT.LeafPacking
public import BHPT.SmallCoreStock

@[expose] public section

/-! A closed C benchmark: arbitrary-size, arbitrary-count families of
actual stars pack into the full complete host. Requests are original
edge occurrences (not just numerical per-bin demands). -/
namespace BHPT.SmallCore

variable {m n : Nat}

def StarRoot (T : Tree) (r : Fin T.order) : Prop :=
  ∀ e ∈ T.graph.edges, endpoint e r

theorem mass_finRange (f : Fin m → Nat) :
    mass (List.finRange m) f = Series f := by
  simp [mass,Series,List.finRange,List.map_ofFn,Function.comp_def]

theorem occurrence_bucket (F : Family m) (c : Fin m → Fin v) (x : Fin v) :
    (bucket (Leaf.occurrences F) (fun e => c e.1) x).length =
      binLoad (fun i => (F i).size) c x := by
  simp only [bucket,Leaf.occurrences,List.filter_flatMap,List.filter_map,
    List.length_flatMap]
  unfold binLoad Series
  rw [show (List.finRange m).map (fun i : Fin m =>
      (((F i).graph.edges.filter
        ((fun (o : Leaf.Occurrence F) => decide (c o.fst=x)) ∘ fun e => ⟨i,e⟩)).map
            (fun e => (⟨i,e⟩ : Leaf.Occurrence F))).length) =
      List.ofFn (fun i : Fin m => if c i=x then (F i).size else 0) by
    rw [List.finRange,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    by_cases eq : c i=x <;> simp [Function.comp_def,eq,Tree.size]]

private theorem incident_spoke (T : Tree) {r x : Fin T.order} (ne : x ≠ r) :
    ∃ e ∈ T.graph.edges, endpoint e x := by
  let p := Classical.choice (T.connected x r)
  cases h : p.tail with
  | nil =>
    exact False.elim (ne (by simpa [h] using p.endpoint))
  | cons y ys =>
    have first := p.isWalk
    rw [h] at first
    obtain ⟨e,he,hx,_⟩ := T.graph.edge_hits first.1
    exact ⟨e,he,hx⟩

private theorem spoke_unique (T : Tree) {r x : Fin T.order}
    (star : StarRoot T r) (ne : x ≠ r) {e f : Edge T.order}
    (he : e∈T.graph.edges) (hf : f∈T.graph.edges)
    (ex : endpoint e x) (fx : endpoint f x) : e=f := by
  have a := ((endpoint_left_or_other (star e he)).mp ex).resolve_left ne
  have b := ((endpoint_left_or_other (star f hf)).mp fx).resolve_left ne
  calc
    e = Edge.ofDistinct r (other r e) (other_ne r e (star e he)) :=
      (other_recovers r e (star e he)).symm
    _ = Edge.ofDistinct r (other r f) (other_ne r f (star f hf)) := by
      congr 1
      exact a.symm.trans b
    _ = f := other_recovers r f (star f hf)

private noncomputable def leafSpoke {T : Tree} {r x : Fin T.order} (ne : x ≠ r) :
    {e // e ∈ T.graph.edges} :=
  ⟨Classical.choose (incident_spoke T ne),(Classical.choose_spec (incident_spoke T ne)).1⟩

private theorem leafSpoke_endpoint {T : Tree} {r x : Fin T.order} (ne : x ≠ r) :
    endpoint (leafSpoke ne : Edge T.order) x :=
  (Classical.choose_spec (incident_spoke T ne)).2

/-- The receipts pay literal original edge occurrences, not just their
per-bin totals. Each selected edge is a physical host edge and each
choice is globally injective. -/
theorem star_packing_from_receipts (F : Family m) (r : (i : Fin m) → Fin (F i).order)
    (star : ∀ i, StarRoot (F i) (r i)) (center : Fin m → Fin (hostOrder n))
    (pay : {o // o ∈ Leaf.occurrences F} → Edge (hostOrder n))
    (paid : ∀ o, endpoint (pay o) (center o.val.1))
    (unique : ∀ {a b}, pay a=pay b → a=b) : Nonempty (Packing n F) := by
  classical
  let token (i : Fin m) (e : {e // e ∈ (F i).graph.edges}) :
      {o // o ∈ Leaf.occurrences F} := ⟨⟨i,e.val⟩,Leaf.occurs_iff.mpr e.property⟩
  let fin (i : Fin m) (x : Fin (F i).order) : Fin (hostOrder n) :=
    if h : x=r i then center i else other (center i) (pay (token i (leafSpoke h)))
  have receipt_inc (i : Fin m) (e : {e // e ∈ (F i).graph.edges}) :=
    paid (token i e)
  have leaf_value (i : Fin m) {x : Fin (F i).order} (h : x ≠ r i)
      (e : {e // e∈(F i).graph.edges}) (hit : endpoint e.val x) :
      fin i x = other (center i) (pay (token i e)) := by
    have spokes : leafSpoke h = e := Subtype.ext
      (spoke_unique (F i) (star i) h (leafSpoke h).property e.property
        (leafSpoke_endpoint h) hit)
    simp only [fin,dite_eq_right h,spokes]
  have root_value (i : Fin m) : fin i (r i) = center i := by simp [fin]
  have inj (i : Fin m) {x y : Fin (F i).order} (h : fin i x=fin i y) : x=y := by
    by_cases hx : x=r i <;> by_cases hy : y=r i
    · exact hx.trans hy.symm
    · rw [hx,root_value,leaf_value i hy (leafSpoke hy) (leafSpoke_endpoint hy)] at h
      exact False.elim (other_ne _ _ (receipt_inc i (leafSpoke hy)) h)
    · rw [hy,root_value,leaf_value i hx (leafSpoke hx) (leafSpoke_endpoint hx)] at h
      exact False.elim (other_ne _ _ (receipt_inc i (leafSpoke hx)) h.symm)
    · let e := leafSpoke hx
      let f := leafSpoke hy
      have same : other (center i) (pay (token i e)) = other (center i) (pay (token i f)) := by
        rw [← leaf_value i hx e (leafSpoke_endpoint hx),
          ← leaf_value i hy f (leafSpoke_endpoint hy)]
        exact h
      have spend : pay (token i e) = pay (token i f) := by
        calc
          _ = Edge.ofDistinct _ _ (other_ne _ _ (receipt_inc i e)) :=
            (other_recovers _ _ (receipt_inc i e)).symm
          _ = Edge.ofDistinct _ _ (other_ne _ _ (receipt_inc i f)) := by congr 1
          _ = _ := other_recovers _ _ (receipt_inc i f)
      have eq := congrArg (fun o : {o // o ∈ Leaf.occurrences F} => o.val) (unique spend)
      have sameSpoke : e.val = f.val := by
        change (Sigma.mk i e.val : Leaf.Occurrence F) = Sigma.mk i f.val at eq
        exact eq_of_heq (Sigma.mk.inj eq).2
      have xx := (endpoint_left_or_other (star i e.val e.property)).mp (leafSpoke_endpoint hx)
      have yy := (endpoint_left_or_other (star i f.val f.property)).mp (leafSpoke_endpoint hy)
      exact (xx.resolve_left hx).trans (by rw [sameSpoke]; exact (yy.resolve_left hy).symm)
  let embed (i : Fin m) : Edge.Embedding (F i).order (hostOrder n) :=
    ⟨fin i,inj i⟩
  have literal (o : {o // o ∈ Leaf.occurrences F}) :
      Edge.map (embed o.val.1) o.val.2 = pay o := by
    obtain ⟨⟨i,e⟩,ho⟩ := o
    have he : e ∈ (F i).graph.edges := Leaf.occurs_iff.mp ho
    let P := pay (token i ⟨e,he⟩)
    have nc := other_ne _ _ (receipt_inc i ⟨e,he⟩)
    have isP := other_recovers _ _ (receipt_inc i ⟨e,he⟩)
    have phys : P.val = Orientation.name (center i,other (center i) P) :=
      (congrArg Subtype.val isP).symm.trans (Leaf.name_ofDistinct nc)
    apply Subtype.ext
    have mapVal : (Edge.map (embed i) e).val = Orientation.name (fin i e.low,fin i e.high) :=
      Leaf.name_ofDistinct _
    change (Edge.map (embed i) e).val = P.val
    rw [phys,mapVal]
    rcases star i e he with atLow | atHigh
    · have ne : e.high ≠ r i := fun eq => e.low_ne_high (atLow.symm.trans eq.symm)
      rw [show fin i e.low = center i from atLow ▸ root_value i,
        leaf_value i ne ⟨e,he⟩ (.inr rfl)]
    · have ne : e.low ≠ r i := fun eq => e.low_ne_high (eq.trans atHigh)
      rw [show fin i e.high = center i from atHigh ▸ root_value i,
        leaf_value i ne ⟨e,he⟩ (.inl rfl)]
      change Orientation.name (Prod.swap (center i,other (center i) P)) =
        Orientation.name (center i,other (center i) P)
      exact Orientation.name_swap _
  have noDup : ((Leaf.occurrences F).map (fun o => Edge.map (embed o.1) o.2)).Nodup :=
    List.pairwise_map.mpr ((Leaf.occurrences_unique F).imp_of_mem
      (fun {a b} ha hb ne eq => by
        apply ne
        have same : pay ⟨a,ha⟩=pay ⟨b,hb⟩ := by
          rw [← literal ⟨a,ha⟩,← literal ⟨b,hb⟩]
          exact eq
        exact congrArg Subtype.val (unique same)))
  rw [Leaf.map_occurrences] at noDup
  exact ⟨⟨embed,noDup⟩⟩

/-- Arbitrary counts and sizes of stars, including one-edge and isolated
guests, satisfy the original packing statement. -/
theorem pack_stars (F : Family m) (fit : Fits n F)
    (stars : ∀ i, ∃ root, StarRoot (F i) root) : Nonempty (Packing n F) := by
  let size : Fin m → Nat := fun i => (F i).size
  let place : Fin m → Fin (hostOrder n) := allocate size
  let load := binLoad size place
  have massBound : Series load ≤ n*hostOrder n := by
    rw [sum_binLoad]
    exact fit.2
  have pos : 0 < hostOrder n := by unfold hostOrder; omega
  have hm : Series size < hostOrder n*(n+1) := by
    have a : Series size ≤ n*hostOrder n := fit.2
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (hostOrder n) n]
    omega
  have bounds (x : Fin (hostOrder n)) : load x ≤ 2*n := allocate_ceiling size fit.1 hm x
  have span (x y : Fin (hostOrder n)) : load x ≤ load y+n := allocate_span size fit.1 x y
  have orientation := orient_original_bins n load (List.finRange _)
    (List.nodup_finRange _) bounds span
    (.inl ⟨rfl,by rwa [mass_finRange]⟩)
  have all : ((Edge.graphComplete (hostOrder n)).induce (List.finRange _)).edges =
      Edge.complete (hostOrder n) := by simp [Graph.induce,Edge.graphComplete]
  rw [all] at orientation
  obtain ⟨Q⟩ := orientation
  let R := Leaf.occurrences F
  let key : Leaf.Occurrence F → Fin (hostOrder n) := fun o => place o.1
  let palette := Q.outgoing
  have enough (x : Fin (hostOrder n)) : (bucket R key x).length ≤ (palette x).length := by
    change (bucket (Leaf.occurrences F) (fun o => place o.1) x).length ≤ (Q.outgoing x).length
    rw [occurrence_bucket]
    exact Q.complete_outgoing n load bounds x
  obtain ⟨pick,pays,inj⟩ := assign_by_buckets R key palette
    (Q.outgoing_nodup (Edge.complete_nodup _))
    (fun ha hb => (Q.outgoing_mem.mp ha).symm.trans (Q.outgoing_mem.mp hb)) enough
  refine star_packing_from_receipts F (fun i => Classical.choose (stars i))
    (fun i => Classical.choose_spec (stars i)) place (fun o => (pick o).val) ?_ ?_
  · intro o
    have tail := Q.outgoing_mem.mp (pays o)
    change endpoint (pick o).val (key o.val)
    rw [← tail]
    exact Q.tail_incident (pick o)
  · intro a b eq
    exact inj (Subtype.ext eq)

private theorem walk_inside_two (G : Graph v) (a b : Fin v)
    (closed : ∀ x y, x=a ∨ x=b → G.Adj x y → y=a ∨ y=b) (L : List (Fin v))
    (x : Fin v) (hx : x=a ∨ x=b) (walk : G.walk x L) :
    Graph.endFrom x L = a ∨ Graph.endFrom x L = b := by
  induction L generalizing x with
  | nil => exact hx
  | cons y L ih => exact ih y (closed x y hx walk.1) walk.2

/-- If all labels other than the proposed root have degree at most one,
connectivity forces every original edge to meet that root. -/
theorem star_of_degree (T : Tree) (r : Fin T.order)
    (few : ∀ x, x ≠ r → T.graph.degree x ≤ 1) : StarRoot T r := by
  intro e he
  apply Classical.byContradiction
  intro no
  have neL : e.low ≠ r := fun eq => no (.inl eq.symm)
  have neH : e.high ≠ r := fun eq => no (.inr eq.symm)
  have eh : T.graph.Adj e.low e.high := ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  have stable (x y : Fin T.order) (hx : x=e.low ∨ x=e.high) (adj : T.graph.Adj x y) :
      y=e.low ∨ y=e.high := by
    rcases hx with rfl | rfl
    · refine .inr (Classical.byContradiction fun ne => ?_)
      exact Nat.not_le_of_gt (T.graph.degree_two_of_distinct_neighbors adj eh ne)
        (few e.low neL)
    · refine .inl (Classical.byContradiction fun ne => ?_)
      exact Nat.not_le_of_gt
        (T.graph.degree_two_of_distinct_neighbors adj (T.graph.adj_symm eh) ne)
        (few e.high neH)
  let p := Classical.choice (T.connected e.low r)
  have whereEnd := walk_inside_two T.graph e.low e.high stable p.tail e.low (.inl rfl) p.isWalk
  have endEq : Graph.endFrom e.low p.tail = r :=
    Option.some.inj ((Graph.getLast?_eq_endFrom e.low p.tail).symm.trans p.endpoint)
  rw [endEq] at whereEnd
  exact no whereEnd

/-- The core statistic is measured on the original guest. A core of
order 0 or 1 gives the star benchmark, including trivial guests. -/
theorem star_of_at_most_one_core (T : Tree) (small : T.coreCount ≤ 1) :
    ∃ r, StarRoot T r := by
  by_cases has : ∃ r, r ∈ T.coreLabels
  · obtain ⟨r,hr⟩ := has
    refine ⟨r,star_of_degree T r ?_⟩
    intro x ne
    by_cases light : T.graph.degree x ≤ 1
    · exact light
    · have xin := (T.mem_coreLabels x).mpr (by omega)
      have both : [x,r] ⊆ T.coreLabels := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact xin
        · have eq : y=r := by simpa using hy
          exact eq.symm ▸ hr
      have nd : [x,r].Nodup := by simp [ne]
      have htwo := nd.length_le_of_subset both
      change 2 ≤ T.coreCount at htwo
      omega
  · let r : Fin T.order := ⟨0,T.nonempty⟩
    refine ⟨r,star_of_degree T r ?_⟩
    intro x _
    by_cases light : T.graph.degree x ≤ 1
    · exact light
    · exact False.elim (has ⟨x,(T.mem_coreLabels x).mpr (by omega)⟩)

/-- A complete special case of C with no branch hypothesis:
zero aggregate nonleaf excess, including lists longer than the host. -/
theorem pack_core_zero (F : Family m) (fit : Fits n F)
    (emptyCore : coreStock F = 0) : Nonempty (Packing n F) := by
  apply pack_stars F fit
  intro i
  have bound := series_le
    (fun j => if i=j then (F i).coreExcess else 0)
    (fun j => (F j).coreExcess) (fun j => by
      split
      · rename_i eq
        simp [eq]
      · exact Nat.zero_le _)
  rw [series_point] at bound
  change (F i).coreExcess ≤ coreStock F at bound
  apply star_of_at_most_one_core
  change (F i).coreCount - 1 ≤ _ at bound
  omega

end BHPT.SmallCore
