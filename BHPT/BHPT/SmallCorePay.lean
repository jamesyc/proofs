module
public import BHPT.SmallCoreOrientation

@[expose] public section

/-! Exact outgoing resources and indexed payment within a bin. A graph
orientation pays an original edge once, not once per incident bin. -/

namespace BHPT.SmallCore

variable {v : Nat}

theorem other_is_endpoint (x : Fin v) (e : Edge v) : endpoint e (other x e) := by
  unfold other
  split
  · exact .inr rfl
  · exact .inl rfl

theorem endpoint_left_or_other {x z : Fin v} {e : Edge v} (h : endpoint e x) :
    endpoint e z ↔ z=x ∨ z=other x e := by
  rcases h with rfl | rfl
  · simp [endpoint,other]
  · simp [endpoint,other,e.low_ne_high.symm,or_comm]

theorem other_ofDistinct {x y : Fin v} (ne : x ≠ y) :
    other x (Edge.ofDistinct x y ne) = y := by
  unfold Edge.ofDistinct
  split <;> simp [other,Edge.low,Edge.high,ne]

theorem ofDistinct_incident {x y : Fin v} (ne : x ≠ y) :
    endpoint (Edge.ofDistinct x y ne) x := by
  unfold Edge.ofDistinct
  split
  · exact .inl rfl
  · exact .inr rfl

theorem complete_degree (x : Fin v) : (Edge.graphComplete v).degree x = v-1 := by
  let E := (Edge.complete v).filter (Graph.incident x)
  let N := (List.finRange v).erase x
  have map_unique : (E.map (other x)).Nodup := by
    apply List.pairwise_map.mpr
    exact ((Edge.complete_nodup v).filter _).imp_of_mem
      (fun {e f} he hf ne eq => by
        have h₁ : endpoint e x := by
          simpa [Graph.incident,endpoint] using (List.mem_filter.mp he).2
        have h₂ : endpoint f x := by
          simpa [Graph.incident,endpoint] using (List.mem_filter.mp hf).2
        apply ne
        calc
          e = Edge.ofDistinct x (other x e) (other_ne x e h₁) := (other_recovers x e h₁).symm
          _ = Edge.ofDistinct x (other x f) (other_ne x f h₂) := by congr 1
          _ = f := other_recovers x f h₂)
  have labels_match : ∀ y, y ∈ E.map (other x) ↔ y ∈ N := by
    intro y
    constructor
    · intro hy
      obtain ⟨e,he,eq⟩ := List.mem_map.mp hy
      have hi : endpoint e x := by
        simpa [Graph.incident,endpoint] using (List.mem_filter.mp he).2
      have ne : y ≠ x := by rw [← eq]; exact (other_ne x e hi).symm
      exact (List.mem_erase_of_ne ne).mpr (List.mem_finRange y)
    · intro hy
      have ne : x ≠ y := by
        intro eq
        exact (List.nodup_finRange v).not_mem_erase (eq.symm ▸ hy)
      let e := Edge.ofDistinct x y ne
      exact List.mem_map.mpr
        ⟨e,List.mem_filter.mpr ⟨Edge.mem_complete e,decide_eq_true (ofDistinct_incident ne)⟩,
         other_ofDistinct ne⟩
  have len := ((List.perm_ext_iff_of_nodup map_unique
    ((List.nodup_finRange v).erase x)).mpr labels_match).length_eq
  simp only [List.length_map,List.length_erase_of_mem (List.mem_finRange x),
    List.length_finRange] at len
  exact len

namespace HeadQuota

variable {E : List (Edge v)} {cap : Fin v → Nat}

def tail (Q : HeadQuota E cap) (e : {e // e ∈ E}) : Fin v := other (Q.slot e).1 e.val

theorem tail_incident (Q : HeadQuota E cap) (e : {e // e∈E}) :
    SmallCore.endpoint e.val (Q.tail e) :=
  other_is_endpoint _ _

def outgoing (Q : HeadQuota E cap) (x : Fin v) : List {e // e∈E} :=
  E.attach.filter fun e => decide (Q.tail e = x)

theorem outgoing_mem (Q : HeadQuota E cap) {x : Fin v} {e : {e // e∈E}} :
    e∈Q.outgoing x ↔ Q.tail e = x := by simp [outgoing]

theorem outgoing_nodup (Q : HeadQuota E cap) (nd : E.Nodup) (x : Fin v) :
    (Q.outgoing x).Nodup := by
  have map_nd : (E.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have att := List.Pairwise.of_map Subtype.val
    (fun _ _ ne h => ne (congrArg Subtype.val h)) map_nd
  exact att.filter _

theorem incident_balance (Q : HeadQuota E cap) (x : Fin v) :
    Q.indegree x + (Q.outgoing x).length = (E.filter (Graph.incident x)).length := by
  let inc : List {e // e∈E} := E.attach.filter fun e => Graph.incident x e.val
  let heads : {e // e∈E} → Bool := fun e => decide ((Q.slot e).1 = x)
  let tails : {e // e∈E} → Bool := fun e => decide (Q.tail e = x)
  have to_inc (e : {e // e∈E}) :
      Graph.incident x e.val = true ↔ (Q.slot e).1 = x ∨ Q.tail e = x := by
    have h := endpoint_left_or_other (z := x) (Q.endpoint e)
    have hh : Graph.incident x e.val = true ↔ SmallCore.endpoint e.val x := by
      simp [Graph.incident,SmallCore.endpoint]
    exact hh.trans (h.trans ⟨
      fun h => h.elim (fun eq => .inl eq.symm) (fun eq => .inr eq.symm),
      fun h => h.elim (fun eq => .inl eq.symm) (fun eq => .inr eq.symm)⟩)
  have uniq (e : {e // e∈E}) : (Q.slot e).1 ≠ Q.tail e :=
    other_ne _ _ (Q.endpoint e)
  have first : inc.filter heads = E.attach.filter heads := by
    simp only [inc,List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases h : (Q.slot e).1 = x
    · have yes := (to_inc e).mpr (.inl h)
      simp [heads,h,yes]
    · simp [heads,h]
  have second : inc.filter (fun e => !heads e) = E.attach.filter tails := by
    simp only [inc,List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases h : (Q.slot e).1 = x
    · have ne : Q.tail e ≠ x := fun eq => uniq e (h.trans eq.symm)
      simp [heads,tails,h,ne]
    · by_cases t : Q.tail e = x
      · have yes := (to_inc e).mpr (.inr t)
        simp [heads,tails,h,t,yes]
      · have no : Graph.incident x e.val = false := by
          cases b : Graph.incident x e.val
          · rfl
          · exact False.elim (((to_inc e).mp b).elim h t)
        simp [heads,tails,h,t,no]
  have rest := Graph.length_filter_split inc heads
  rw [first,second] at rest
  have map_eq : inc.map Subtype.val = E.filter (Graph.incident x) := by
    change (E.attach.filter (Graph.incident x ∘ Subtype.val)).map Subtype.val = _
    rw [← List.filter_map,List.attach_map_subtype_val]
  change (E.attach.filter heads).length + (E.attach.filter tails).length = _
  rw [rest,← List.length_map (f := Subtype.val),map_eq]

/-- The actual complement of the head budget supplies all the requested
outgoing edges at once. No outgoing edge is eligible at another tail. -/
theorem complete_outgoing (n : Nat) (load : Fin (hostOrder n) → Nat)
    (bounded : ∀ x, load x ≤ 2*n)
    (Q : HeadQuota (Edge.complete (hostOrder n)) (fun x => 2*n-load x))
    (x : Fin (hostOrder n)) : load x ≤ (Q.outgoing x).length := by
  have sum := Q.incident_balance x
  have deg := complete_degree x
  have hi := Q.enforces (Edge.complete_nodup _) x
  have bx := bounded x
  change Q.indegree x ≤ 2*n-load x at hi
  change ((Edge.complete (hostOrder n)).filter (Graph.incident x)).length =
    hostOrder n - 1 at deg
  rw [deg] at sum
  have hsize : hostOrder n - 1 = 2*n := by unfold hostOrder; omega
  rw [hsize] at sum
  omega

end HeadQuota

def bucket {γ : Type} [DecidableEq γ] (L : List α) (key : α → γ) (g : γ) : List α :=
  L.filter fun x => decide (key x = g)

theorem mem_bucket {γ : Type} [DecidableEq γ] (L : List α)
    (key : α → γ) (g : γ) (x : α) :
    x ∈ bucket L key g ↔ x∈L ∧ key x=g := by simp [bucket]

/-- Independently index each bucket by its literal list. Palettes are
position-disjoint, so choosing a resource by the common local index
pays all requests injectively. -/
theorem assign_by_buckets {γ : Type} [DecidableEq γ] (L : List α) (key : α → γ)
    (palette : γ → List β) (unique : ∀ g, (palette g).Nodup)
    (disjoint : ∀ {g h y}, y ∈ palette g → y ∈ palette h → g=h)
    (fits : ∀ g, (bucket L key g).length ≤ (palette g).length) :
    ∃ f : {x // x∈L} → β, (∀ x, f x ∈ palette (key x.val)) ∧
      (∀ {x y}, f x=f y → x=y) := by
  have indexed (x : {x // x∈L}) : ∃ i : Fin (bucket L key (key x.val)).length,
      (bucket L key (key x.val)).get i = x.val :=
    List.mem_iff_get.mp ((mem_bucket ..).mpr ⟨x.property,rfl⟩)
  let idx (x : {x // x∈L}) := Classical.choose (indexed x)
  let f (x : {x // x∈L}) : β :=
    (palette (key x.val)).get ⟨(idx x).val,Nat.lt_of_lt_of_le (idx x).isLt (fits _)⟩
  have owned (x : {x // x∈L}) : f x ∈ palette (key x.val) := List.get_mem ..
  refine ⟨f,owned,?_⟩
  intro x y eq
  have sameGroup := disjoint (owned x) (eq.symm ▸ owned y)
  have out? (z : {x // x∈L}) :
      (palette (key z.val))[(idx z).val]? = some (f z) :=
    List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (idx z).isLt (fits _))
  have source? (z : {x // x∈L}) :
      (bucket L key (key z.val))[(idx z).val]? = some z.val := by
    rw [List.getElem?_eq_getElem (idx z).isLt]
    exact congrArg some (Classical.choose_spec (indexed z))
  have amounts : (palette (key x.val))[(idx x).val]? =
      (palette (key x.val))[(idx y).val]? := by
    rw [out? x, sameGroup, out? y,eq]
  have ij : (idx x).val = (idx y).val :=
    (unique _).eq_of_getElem?_eq (Nat.lt_of_lt_of_le (idx x).isLt (fits _)) amounts
  have equal : (bucket L key (key x.val))[(idx x).val]? =
      (bucket L key (key y.val))[(idx y).val]? := by rw [ij,sameGroup]
  rw [source? x,source? y] at equal
  exact Subtype.ext (Option.some.inj equal)

end BHPT.SmallCore
