module
public import ErdosPosa.DenseRetirement
public import ErdosPosa.Choices

@[expose] public section
namespace ErdosPosa

/-- Assigning each leaf to one adjacent center, or dropping it, defines a
disjoint-star contraction. Vertices playing the role of centers are never
assigned to one another. -/
def starHome {A B : Type} (assign : B → Option A) : A ⊕ B → Option A
  | .inl a => some a
  | .inr b => assign b

def contracted {A B : Type} (J : Graph (A ⊕ B)) (assign : B → Option A) : Graph A where
  adj a b := a ≠ b ∧ ∃ u v, starHome assign u = some a ∧
    starHome assign v = some b ∧ J.adj u v
  symm := by
    rintro a b ⟨hne,u,v,hu,hv,he⟩
    exact ⟨hne.symm,v,u,hv,hu,J.symm he⟩
  loopless := fun _ h => h.1 rfl

def assignmentStarQuotient {A B : Type} (J : Graph (A ⊕ B)) (assign : B → Option A)
    (assignAdjacent : ∀ b a, assign b = some a → J.adj (.inl a) (.inr b)) :
    StarQuotient J (contracted J assign) where
  home := starHome assign
  center := Sum.inl
  hasCenter := fun _ => rfl
  star := by
    rintro a (b|b) hb
    · exact Or.inl (congrArg Sum.inl (Option.some.inj hb))
    · exact Or.inr (assignAdjacent b a hb)
  realizes := fun h => h.2

theorem contracted_retain_direct {A B : Type} {J : Graph (A ⊕ B)}
    {assign : B → Option A} {a b : A} (h : J.adj (.inl a) (.inl b)) :
    (contracted J assign).adj a b := by
  refine ⟨?_,.inl a,.inl b,rfl,rfl,h⟩
  intro he
  subst b
  exact J.loopless _ h

theorem contracted_retain_witness {A B : Type} {J : Graph (A ⊕ B)}
    {assign : B → Option A} {a b : A} {x : B} (hne : a ≠ b)
    (ha : J.adj (.inl a) (.inr x)) (hb : J.adj (.inl b) (.inr x))
    (h : assign x = some a ∨ assign x = some b) :
    (contracted J assign).adj a b := by
  rcases h with h | h
  · exact ⟨hne,.inr x,.inl b,h,rfl,J.symm hb⟩
  · exact ⟨hne,.inl a,.inr x,rfl,h,ha⟩

def StarQuotient.subgraph {V Q : Type} {G : Graph V} {K K' : Graph Q}
    (S : StarQuotient G K) (h : ∀ {u v}, K'.adj u v → K.adj u v) :
    StarQuotient G K' where
  home := S.home
  center := S.center
  hasCenter := S.hasCenter
  star := S.star
  realizes := fun e => S.realizes (h e)

theorem assignments_coord {A : Type} (pre : List (List A)) (L : List A)
    (post : List (List A)) {x : List A} {a : A}
    (hx : x ∈ assignments (pre ++ L::post))
    (ha : x[pre.length]? = some a) : a ∈ L := by
  induction pre generalizing x with
  | nil =>
    have hh := hx
    simp only [List.nil_append,assignments,List.mem_flatMap] at hh
    obtain ⟨b,hb,hx⟩ := hh
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    simp only [List.length_nil,List.getElem?_cons_zero,Option.some.injEq] at ha
    exact ha ▸ hb
  | cons Hd Tl ih =>
    have hh := hx
    simp only [List.cons_append,assignments,List.mem_flatMap] at hh
    obtain ⟨b,_,hx⟩ := hh
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact ih hv (by simpa only [List.length_cons,List.getElem?_cons_succ] using ha)

private theorem bool_count_as_filter {A : Type} (xs : List A) (test : A → Bool) :
    (xs.map (fun x => (test x).toNat)).sum = (xs.filter test).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [h,ih,Nat.add_comm]

noncomputable def chooseEither {A : Type} (a b x : A) : Bool := by
  classical
  exact decide (x=a ∨ x=b)

private theorem two_choice_wins {A : Type} (L : List A) {a b : A}
    (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    2 ≤ (L.map (fun x => (chooseEither a b x).toNat)).sum := by
  classical
  rw [bool_count_as_filter]
  have hab : ([a,b] : List A).Nodup := by simpa using hne
  exact hab.length_le_of_subset (fun {x} hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    exact List.mem_filter.mpr ⟨hx.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb),by simp [chooseEither,hx]⟩)

/-- Uniform independent choices give the §4.2 density bound for either a
small-center torso or the auxiliary graph on large centers. The caller
only supplies its candidate graph and the relevant list of neighbors for
each assigned vertex. The term `bound` is a scaled degree cap on all
contraction outcomes. This theorem works with ordered arcs directly. -/
theorem degree_bound_by_contractions {A B : Type} {J : Graph (A ⊕ B)}
    {K : Graph A} (vertices : List A) (hnd : vertices.Nodup)
    (Ls : List (List A)) (allNonempty : ∀ X ∈ Ls, 0 < X.length)
    (index : B → Option Nat) (q bound : Nat) (hq : 2 ≤ q)
    (neighbors : B → List A)
    (hindex : ∀ x i, index x = some i →
      ∃ pre post, Ls = pre ++ neighbors x :: post ∧ i = pre.length)
    (hneighbor : ∀ x a, a ∈ neighbors x → J.adj (.inl a) (.inr x))
    (hbound : ∀ x, (neighbors x).length ≤ q)
    (candidate : ∀ {a b}, K.adj a b → J.adj (.inl a) (.inl b) ∨
      ∃ x i, index x = some i ∧ a ∈ neighbors x ∧ b ∈ neighbors x)
    (sparse : ∀ assign : B → Option A,
      (∀ x a, assign x = some a → J.adj (.inl a) (.inr x)) →
        arcCount (contracted J assign) vertices ≤ bound*vertices.length) :
    2*arcCount K vertices ≤ q*(bound*vertices.length) := by
  classical
  let assign (L : List A) := fun x : B => (index x).bind (fun i => L[i]?)
  let kept (L : List A) (e : A×A) := decide ((contracted J (assign L)).adj e.1 e.2)
  have hsur : ∀ e ∈ graphArcs K vertices,
      2*(assignments Ls).length ≤ q*((assignments Ls).map (fun o => (kept o e).toNat)).sum := by
    rintro ⟨a,b⟩ he
    have heK := (mem_graphArcs.mp he).2.2
    have hne : a ≠ b := by
      intro h
      subst b
      exact K.loopless _ heK
    rcases candidate heK with hd | ⟨x,i,hindexX,ha,hb⟩
    · have heq (o : List A) : (kept o (a,b)).toNat = 1 := by
        have hret := contracted_retain_direct (assign := assign o) hd
        simp [kept,hret]
      rw [List.map_congr_left (fun o _ => heq o),List.map_const',List.sum_replicate_nat,Nat.mul_one]
      exact Nat.mul_le_mul_right _ hq
    · obtain ⟨pre,post,hLs,hi⟩ := hindex x i hindexX
      let test := chooseEither a b
      have hwin := two_choice_wins (neighbors x) ha hb hne
      have hprob := coordinate_survives pre (neighbors x) post test (hbound x) hwin
      rw [← hLs] at hprob
      have hm : successCount Ls pre.length test ≤
          ((assignments Ls).map (fun o => (kept o (a,b)).toNat)).sum := by
        unfold successCount
        apply sum_monotone_here
        intro o _
        cases h : succeeds o pre.length test with
        | false => simp
        | true =>
          have hxy : assign o x = some a ∨ assign o x = some b := by
            unfold succeeds at h
            cases ho : o[pre.length]? with
            | none => simp [ho] at h
            | some v =>
              simp [ho,test,chooseEither] at h
              simp [assign,hindexX,hi,ho,h]
          have hr := contracted_retain_witness hne (hneighbor x a ha) (hneighbor x b hb) hxy
          simp [kept,hr]
      exact Nat.le_trans hprob (Nat.mul_le_mul_left q hm)
  apply count_surviving_edges (assignments Ls) (graphArcs K vertices)
    (assignments_nonempty Ls allNonempty) kept hsur
  intro o ho
  have hout : ∀ x a, assign o x = some a → J.adj (.inl a) (.inr x) := by
    intro x a ha
    cases hix : index x with
    | none => simp [assign,hix] at ha
    | some i =>
      obtain ⟨pre,post,hLs,hi⟩ := hindex x i hix
      apply hneighbor
      rw [hLs] at ho
      exact assignments_coord pre (neighbors x) post ho (by simpa [assign,hix,hi] using ha)
  rw [bool_count_as_filter]
  have hnodup := (List.filter_sublist (p := kept o)).nodup (graphArcs_nodup (G := K) hnd)
  have hsub : (graphArcs K vertices).filter (kept o) ⊆ graphArcs (contracted J (assign o)) vertices := by
    rintro ⟨a,b⟩ hh
    obtain ⟨hab,hkept⟩ := List.mem_filter.mp hh
    obtain ⟨ha,hb,_⟩ := mem_graphArcs.mp hab
    exact mem_graphArcs.mpr ⟨ha,hb,of_decide_eq_true hkept⟩
  exact Nat.le_trans (hnodup.length_le_of_subset hsub) (sparse (assign o) hout)

private theorem idxOf_split {A : Type} [BEq A] [LawfulBEq A] (xs : List A)
    {x : A} {i : Nat} (h : xs.idxOf? x = some i) :
    ∃ L R : List A, xs = L ++ x::R ∧ i = L.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    by_cases he : a = x
    · subst a
      simp [List.idxOf?_cons] at h
      subst i
      exact ⟨[],xs,rfl,rfl⟩
    · have he' : (a == x) = false := by simp [he]
      simp only [List.idxOf?_cons,he',Bool.false_eq_true,ite_false] at h
      cases hx : xs.idxOf? x with
      | none => simp [hx] at h
      | some j =>
        obtain ⟨L,R,hLR,hj⟩ := ih hx
        simp [hx] at h
        subst i
        exact ⟨a::L,R,by rw [hLR]; rfl,by simp only [List.length_cons]; omega⟩

theorem using_neighbor_lists {A B : Type} [BEq B] [LawfulBEq B] {J : Graph (A ⊕ B)}
    {K : Graph A} (vertices : List A) (hnd : vertices.Nodup)
    (leaves : List B) (neighbors : B → List A)
    (nonempty : ∀ x ∈ leaves, 0 < (neighbors x).length)
    (q bound : Nat) (hq : 2 ≤ q)
    (hneighbor : ∀ x a, a ∈ neighbors x → J.adj (.inl a) (.inr x))
    (hbound : ∀ x, (neighbors x).length ≤ q)
    (candidate : ∀ {a b}, K.adj a b → J.adj (.inl a) (.inl b) ∨
      ∃ x ∈ leaves, a ∈ neighbors x ∧ b ∈ neighbors x)
    (sparse : ∀ assign : B → Option A,
      (∀ x a, assign x = some a → J.adj (.inl a) (.inr x)) →
        arcCount (contracted J assign) vertices ≤ bound*vertices.length) :
    2*arcCount K vertices ≤ q*(bound*vertices.length) := by
  refine degree_bound_by_contractions vertices hnd (leaves.map neighbors) ?_
    leaves.idxOf? q bound hq neighbors ?_ hneighbor hbound ?_ sparse
  · intro L hL
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hL
    exact nonempty x hx
  · intro x i hi
    obtain ⟨pre,post,hEq,hi'⟩ := idxOf_split leaves hi
    exact ⟨pre.map neighbors,post.map neighbors,by rw [hEq,List.map_append,List.map_cons],
      by simpa using hi'⟩
  · intro a b hab
    rcases candidate hab with h | ⟨x,hx,ha,hb⟩
    · exact Or.inl h
    · have hne : leaves.idxOf? x ≠ none := by simp [List.idxOf?_eq_none_iff,hx]
      cases hi : leaves.idxOf? x with
      | none => exact False.elim (hne hi)
      | some i => exact Or.inr ⟨x,i,hi,ha,hb⟩

/-- Embedding the source of a quotient into a larger graph merely adds
unused vertices to the quotient; all star edges remain genuine edges. -/
noncomputable def StarQuotient.embedSource {U V Q : Type} {J : Graph U} {G : Graph V}
    {K : Graph Q} (S : StarQuotient J K) (f : U → V)
    (inj : ∀ {x y}, f x = f y → x = y)
    (adj : ∀ {x y}, J.adj x y → G.adj (f x) (f y)) : StarQuotient G K := by
  classical
  let go (v : V) : Option Q :=
    if hx : ∃ u, f u = v then S.home (Classical.choose hx) else none
  have atImage (u : U) : go (f u) = S.home u := by
    have h : ∃ v, f v = f u := ⟨u,rfl⟩
    have he := inj (Classical.choose_spec h)
    simp only [go,h,dite_true,he]
  refine {
    home := go
    center := fun i => f (S.center i)
    hasCenter := ?_
    star := ?_
    realizes := ?_
  }
  · intro i
    exact (atImage (S.center i)).trans (S.hasCenter i)
  · intro i v hv
    by_cases hy : ∃ u, f u = v
    · obtain ⟨u,rfl⟩ := hy
      exact (S.star ((atImage u).symm.trans hv)).imp (congrArg f) (fun h => adj h)
    · simp [go,hy] at hv
  · intro i j he
    obtain ⟨u,v,hu,hv,h⟩ := S.realizes he
    exact ⟨f u,f v,(atImage u).trans hu,(atImage v).trans hv,adj h⟩

end ErdosPosa
