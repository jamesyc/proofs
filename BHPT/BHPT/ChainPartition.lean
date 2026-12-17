module
public import BHPT.LongestPath

@[expose] public section

namespace BHPT

namespace Graph

variable {v : Nat} {G : Graph v}

def outside (L C : List (Fin v)) : List (Fin v) :=
  L.filter (fun x => decide (x ∉ C))

@[simp] theorem mem_outside {L C : List (Fin v)} {x : Fin v} :
    x ∈ outside L C ↔ x ∈ L ∧ x ∉ C := by simp [outside]

theorem induce_nested (G : Graph v) {L R : List (Fin v)} (sub : R ⊆ L) :
    (G.induce L).induce R = G.induce R := by
  have he : ((G.induce L).induce R).edges = (G.induce R).edges := by
    change (G.edges.filter (fun e => decide (e.low ∈ L ∧ e.high ∈ L))).filter (fun e => decide (e.low ∈ R ∧ e.high ∈ R)) = _
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases hr : e.low ∈ R ∧ e.high ∈ R
    · have hl : e.low ∈ L ∧ e.high ∈ L := ⟨sub hr.1,sub hr.2⟩
      simp [hr,hl]
    · simp [hr]
  cases h : (G.induce L).induce R
  cases h' : G.induce R
  rw [h,h'] at he
  cases he
  rfl

theorem count_split_vertices {L C : List (Fin v)} (ls : L.Nodup) (cs : C.Nodup) (sub : C ⊆ L) :
    C.length + (outside L C).length = L.length := by
  have hd : (C ++ outside L C).Nodup := by
    rw [List.nodup_append]
    exact ⟨cs, ls.filter _, fun a ha b hb eq => (mem_outside.mp hb).2 (eq ▸ ha)⟩
  have hp : (C ++ outside L C).Perm L :=
    (List.perm_ext_iff_of_nodup hd ls).mpr (by
      intro x
      simp only [List.mem_append,mem_outside]
      refine ⟨fun h => h.elim (fun hx => sub hx) And.left,fun hx => ?_⟩
      by_cases hc : x∈C
      · exact .inl hc
      · exact .inr ⟨hx,hc⟩)
  simpa only [List.length_append] using hp.length_eq

theorem length_filter_split (E : List α) (p : α → Bool) :
    (E.filter p).length + (E.filter (fun e => !p e)).length = E.length := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    cases h : p a <;> simp [h] at * <;> omega

theorem count_split_edges (G : Graph v) {L C : List (Fin v)} (sub : C ⊆ L)
    (closed : ∀ x∈C, ∀ y∈L, G.Adj x y → y∈C) :
    (G.induce C).edges.length + (G.induce (outside L C)).edges.length =
      (G.induce L).edges.length := by
  have testing (e : Edge v) (he : e∈G.edges) (hl : e.low∈L) (hh : e.high∈L) :
      e.low∈C ↔ e.high∈C :=
    ⟨fun hc => closed _ hc _ hh ⟨e,he,.inl ⟨rfl,rfl⟩⟩,
      fun hc => closed _ hc _ hl ⟨e,he,.inr ⟨rfl,rfl⟩⟩⟩
  let p : Edge v → Bool := fun e => decide (e.low∈C)
  have h1 : ((G.induce L).edges.filter p) = (G.induce C).edges := by
    simp only [induce, List.filter_filter]
    apply List.filter_congr
    intro e he
    by_cases hl : e.low∈C
    · have hlo := sub hl
      by_cases hh : e.high∈L
      · have hhi := (testing e he hlo hh).mp hl
        simp [p,hl,hh,hlo,hhi]
      · have hc : e.high∉C := fun hm => hh (sub hm)
        simp [p,hl,hh,hc]
    · simp [p,hl]
  have h2 : ((G.induce L).edges.filter (fun e => !p e)) = (G.induce (outside L C)).edges := by
    simp only [induce, List.filter_filter]
    apply List.filter_congr
    intro e he
    by_cases hl : e.low∈L
    · by_cases hh : e.high∈L
      · have hiff := testing e he hl hh
        simp [p,mem_outside,hl,hh,hiff]
      · simp [p,mem_outside,hl,hh]
    · simp [p,mem_outside,hl]
  rw [←h1,←h2]
  exact length_filter_split _ _

theorem walk_to_induced (G : Graph v) (L : List (Fin v)) {x : Fin v} {A : List (Fin v)}
    (h : G.walk x A) (all : ∀ y∈x::A, y∈L) : (G.induce L).walk x A := by
  induction A generalizing x with
  | nil => trivial
  | cons a A ih =>
    exact ⟨(G.adj_induce L).mpr ⟨h.1,all _ (by simp),all _ (by simp)⟩,
      ih h.2 (fun _ hm => all _ (List.mem_cons_of_mem x hm))⟩

def Path.keepIn {x y : Fin v} (p : G.Path x y) (L : List (Fin v))
    (all : ∀ z ∈ x::p.tail, z∈L) : (G.induce L).Path x y :=
  ⟨p.tail,G.walk_to_induced L p.isWalk all,p.endpoint,p.distinct⟩

structure ChainPartition (G : Graph v) (L : List (Fin v)) where
  chains : List (List (Fin v))
  noRepeat : chains.flatten.Nodup
  allVertices : ∀ x, x∈chains.flatten ↔ x∈L
  along : ∀ C∈chains, G.AdjacentAlong C
  edgeCount : (G.induce L).edges.length + chains.length = L.length

/-- Repeatedly remove a closed longest path. Each phase preserves the
actual graph edges; the number of resulting chains is the vertex count
minus the edge count (acyclicity excludes cycles even at degree two). -/
theorem partition_max_degree_two (G : Graph v) (acyclic : G.acyclic)
    (L : List (Fin v)) (nd : L.Nodup) (deg : ∀ x∈L, (G.induce L).degree x ≤ 2) :
    Nonempty (ChainPartition G L) := by
  suffices mk : ∀ k (S : List (Fin v)), S.length ≤ k → S.Nodup →
      (∀ x∈S, (G.induce S).degree x ≤ 2) → Nonempty (ChainPartition G S) by
    exact mk L.length L (Nat.le_refl _) nd deg
  intro k
  induction k with
  | zero =>
    intro S hs _ _
    have e : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst S
    exact ⟨⟨[],List.nodup_nil,by simp,by simp,by simp [induce]⟩⟩
  | succ k ih =>
    intro S hs sDup sDeg
    by_cases hnil : S=[]
    · subst S
      exact ⟨⟨[],List.nodup_nil,by simp,by simp,by simp [induce]⟩⟩
    obtain ⟨M⟩ := G.longest_exists hnil
    let C := M.vertices
    let R := outside S C
    have subC : C ⊆ S := fun {x} hx => M.inside x hx
    have subR : R ⊆ S := fun {_} hx => (mem_outside.mp hx).1
    have cDup : C.Nodup := M.path.distinct
    have rDup : R.Nodup := sDup.filter _
    have lenSum := count_split_vertices sDup cDup subC
    have lenC : 0 < C.length := by
      change 0 < (M.start :: M.path.tail).length
      simp
    have lenR : R.length ≤ k := by
      change C.length + R.length = S.length at lenSum
      omega
    have rDeg : ∀ x∈R, (G.induce R).degree x ≤ 2 := by
      intro x hx
      rw [← G.induce_nested subR]
      exact Nat.le_trans ((G.induce S).degree_induce_le R x) (sDeg x (subR hx))
    obtain ⟨P⟩ := ih R lenR rDup rDeg
    have cClosed : ∀ x∈C, ∀ y∈S, G.Adj x y → y∈C :=
      fun x hx y hy hxy => M.closed sDeg hx hy ((G.adj_induce S).mpr ⟨hxy,subC hx,hy⟩)
    let q := M.path.liftInduced.keepIn C (fun _ h => h)
    have cntC : (G.induce C).edges.length+1 = C.length :=
      (G.induce C).rooted_count C M.start (induce_acyclic acyclic C) cDup (by simp [C,LongestPath.vertices])
        (fun e he => ((G.mem_induce C e).mp he).2) (fun _ hx => q.take_to hx)
    have cntSplit := G.count_split_edges subC cClosed
    have cntR := P.edgeCount
    refine ⟨⟨C::P.chains,?_,?_,?_,?_⟩⟩
    · simp only [List.flatten_cons,List.nodup_append]
      exact ⟨cDup,P.noRepeat,fun _ hx _ hy eq =>
        (mem_outside.mp ((P.allVertices _).mp hy)).2 (eq ▸ hx)⟩
    · intro x
      simp only [List.flatten_cons,List.mem_append,P.allVertices, R, mem_outside]
      exact ⟨fun h => h.elim (fun hh => subC hh) And.left,fun h => by
        by_cases hc : x∈C
        · exact .inl hc
        · exact .inr ⟨h,hc⟩⟩
    · intro Y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact G.adjacentAlong_of_walk M.path.liftInduced.isWalk
      · exact P.along Y hy
    · change (G.induce S).edges.length + (P.chains.length+1) = S.length
      change (G.induce C).edges.length + (G.induce R).edges.length = (G.induce S).edges.length at cntSplit
      change C.length + R.length = S.length at lenSum
      omega

end Graph
end BHPT
