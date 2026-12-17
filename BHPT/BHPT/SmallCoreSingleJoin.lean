module
public import BHPT.Traversal

@[expose] public section

/-! Gluing along one vertex, independently of the concrete host
relabeling. Paths cannot cross and come back without repeating the
common vertex. -/
namespace BHPT.SmallCore

variable {v : Nat} {G : Graph v} {c : Fin v} {A B : List (Fin v)}

structure SingleJoin (G : Graph v) (c : Fin v) (A B : List (Fin v)) : Prop where
  covers : ∀ x, x∈A ∨ x∈B
  centerA : c∈A
  centerB : c∈B
  common : ∀ {x}, x∈A → x∈B → x=c
  noCross : ∀ {x y}, G.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B)

theorem SingleJoin.swap (S : SingleJoin G c A B) : SingleJoin G c B A :=
  ⟨fun x => (S.covers x).symm,S.centerB,S.centerA,
    fun ha hb => S.common hb ha,fun h => (S.noCross h).symm⟩

theorem SingleJoin.walk_stays (S : SingleJoin G c A B) {x : Fin v} {L : List (Fin v)}
    (hx : x∈A) (ne : x≠c) (avoid : c∉L) (walk : G.walk x L) :
    ∀ z∈x::L, z∈A := by
  induction L generalizing x with
  | nil =>
    intro z hz
    have eq : z=x := by simpa using hz
    exact eq.symm ▸ hx
  | cons y L ih =>
    have yy : y∈A := by
      rcases S.noCross walk.1 with h | h
      · exact h.2
      · exact False.elim (ne (S.common hx h.1))
    have ync : y≠c := fun eq => avoid (List.mem_cons.mpr (.inl eq.symm))
    have avoid' : c∉L := fun hc => avoid (List.mem_cons_of_mem _ hc)
    have rest := ih yy ync avoid' walk.2
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact rest z hz

private theorem list_tail_endpoint {x y : Fin v} {P : List (Fin v)} :
    (x :: (P++[y])).getLast? = some y := by
  change ((x::P)++[y]).getLast? = some y
  rw [List.getLast?_append]
  rfl

/-- A simple path with both endpoints in a side is wholly in that side. -/
theorem SingleJoin.path_stays (S : SingleJoin G c A B) {x y : Fin v}
    (hx : x∈A) (hy : y∈A) (p : G.Path x y) :
    ∀ z∈x::p.tail, z∈A := by
  intro z hz
  apply Classical.byContradiction
  intro no
  have ne : z≠c := fun eq => no (eq.symm ▸ S.centerA)
  have head : z≠x := fun eq => no (eq.symm ▸ hx)
  obtain ⟨L,R,h⟩ := List.append_of_mem ((List.mem_cons.mp hz).resolve_left head)
  let before := x::L
  have whole : x::p.tail = before++z::R := by rw [h]; rfl
  have eq : p.tail = (L++[z])++R := by simpa [List.append_assoc] using h
  let first := p.initial (L++[z]) R eq list_tail_endpoint
  let second := p.suffix before R whole
  have early : c∈before := by
    apply Classical.byContradiction
    intro avoid
    have earlyX : x≠c := fun hx => avoid (List.mem_cons.mpr (.inl hx.symm))
    have avoid' : c∉ L++[z] := by
      intro h
      rcases List.mem_append.mp h with h | h
      · exact avoid (List.mem_cons_of_mem _ h)
      · have eq : c=z := by simpa using h
        exact ne eq.symm
    have inside := S.walk_stays hx earlyX avoid' first.isWalk
    exact no (inside z (by simp))
  have late : c∈R := by
    apply Classical.byContradiction
    intro avoid
    have hb := (S.covers z).resolve_left no
    have inside := S.swap.walk_stays hb ne avoid second.isWalk
    have ym : y∈z::R := List.mem_of_getLast? second.endpoint
    have eq : y=c := S.common hy (inside y ym)
    exact avoid ((List.mem_cons.mp (eq ▸ ym)).resolve_left ne.symm)
  have nd := p.distinct
  rw [whole] at nd
  exact (List.nodup_append.mp nd).2.2 c early c (List.mem_cons_of_mem _ late) rfl

private theorem restrict_walk (G : Graph v) (A : List (Fin v)) {x : Fin v}
    {L : List (Fin v)} (hw : G.walk x L) (inside : ∀ z∈x::L,z∈A) :
    (G.induce A).walk x L := by
  induction L generalizing x with
  | nil => trivial
  | cons y L ih =>
    refine ⟨(G.adj_induce A).mpr ⟨hw.1,inside _ (by simp),inside _ (by simp)⟩,?_⟩
    exact ih hw.2 (fun z h => inside z (List.mem_cons_of_mem _ h))

def restrictSimple (p : G.Path x y) (A : List (Fin v))
    (inside : ∀ z∈x::p.tail,z∈A) : (G.induce A).Path x y :=
  ⟨p.tail,restrict_walk G A p.isWalk inside,p.endpoint,p.distinct⟩

private theorem SingleJoin.cross_stops (S : SingleJoin G c A B)
    {x y : Fin v} (xA : x∈A) (x_notB : x∉B) (y_notA : y∉A)
    (p : G.Path x y) : c∈p.tail := by
  apply Classical.byContradiction
  intro avoid
  have ne : x≠c := fun eq => x_notB (eq.symm ▸ S.centerB)
  exact y_notA (S.walk_stays xA ne avoid p.isWalk y (List.mem_of_getLast? p.endpoint))

private theorem SingleJoin.cross_unique (S : SingleJoin G c A B)
    (a : (G.induce A).acyclic) (b : (G.induce B).acyclic)
    {x y : Fin v} (xA : x∈A) (x_notB : x∉B) (yB : y∈B) (y_notA : y∉A)
    (p q : G.Path x y) : p.tail=q.tail := by
  obtain ⟨P₁,P₂,pEq⟩ := List.append_of_mem (S.cross_stops xA x_notB y_notA p)
  obtain ⟨Q₁,Q₂,qEq⟩ := List.append_of_mem (S.cross_stops xA x_notB y_notA q)
  let p₁ := p.initial (P₁++[c]) P₂ (by simpa [List.append_assoc] using pEq) list_tail_endpoint
  let q₁ := q.initial (Q₁++[c]) Q₂ (by simpa [List.append_assoc] using qEq) list_tail_endpoint
  let p₂ := p.suffix (x::P₁) P₂ (by rw [pEq]; rfl)
  let q₂ := q.suffix (x::Q₁) Q₂ (by rw [qEq]; rfl)
  have fstEq : P₁++[c] = Q₁++[c] := a
    (restrictSimple p₁ A (S.path_stays xA S.centerA p₁))
    (restrictSimple q₁ A (S.path_stays xA S.centerA q₁))
  have sndEq : P₂=Q₂ := b
    (restrictSimple p₂ B (S.swap.path_stays S.centerB yB p₂))
    (restrictSimple q₂ B (S.swap.path_stays S.centerB yB q₂))
  rw [pEq,qEq,(List.append_singleton_inj.mp fstEq).1,sndEq]

/-- The root-identified union of two induced acyclic sides is acyclic. -/
theorem SingleJoin.acyclic (S : SingleJoin G c A B)
    (a : (G.induce A).acyclic) (b : (G.induce B).acyclic) : G.acyclic := by
  intro x y p q
  by_cases xA : x∈A <;> by_cases yA : y∈A
  · exact a (restrictSimple p A (S.path_stays xA yA p))
      (restrictSimple q A (S.path_stays xA yA q))
  · have yB := (S.covers y).resolve_left yA
    by_cases xB : x∈B
    · exact b (restrictSimple p B (S.swap.path_stays xB yB p))
        (restrictSimple q B (S.swap.path_stays xB yB q))
    · exact S.cross_unique a b xA xB yB yA p q
  · have xB := (S.covers x).resolve_left xA
    by_cases yB : y∈B
    · exact b (restrictSimple p B (S.swap.path_stays xB yB p))
        (restrictSimple q B (S.swap.path_stays xB yB q))
    · exact S.swap.cross_unique b a xB xA yA yB p q
  · have xB := (S.covers x).resolve_left xA
    have yB := (S.covers y).resolve_left yA
    exact b (restrictSimple p B (S.swap.path_stays xB yB p))
      (restrictSimple q B (S.swap.path_stays xB yB q))

private theorem endFrom_append (x : Fin v) (L R : List (Fin v)) :
    Graph.endFrom x (L++R) = Graph.endFrom (Graph.endFrom x L) R := by
  induction L generalizing x with
  | nil => rfl
  | cons y L ih => exact ih y

def appendSimple {x y z : Fin v} (p : G.Path x y) (q : G.Path y z)
    (sep : ∀ a∈x::p.tail,∀ b∈q.tail,a≠b) : G.Path x z := by
  have first : Graph.endFrom x p.tail=y :=
    Option.some.inj ((Graph.getLast?_eq_endFrom x p.tail).symm.trans p.endpoint)
  refine ⟨p.tail++q.tail,?_,?_,?_⟩
  · exact (Graph.walk_append _ _ _).mpr ⟨p.isWalk,first.symm ▸ q.isWalk⟩
  · rw [Graph.getLast?_eq_endFrom,endFrom_append,first]
    simpa only [Graph.getLast?_eq_endFrom] using q.endpoint
  · change ((x::p.tail)++q.tail).Nodup
    exact List.nodup_append.mpr ⟨p.distinct,(List.nodup_cons.mp q.distinct).2,sep⟩

private theorem SingleJoin.connect_cross (S : SingleJoin G c A B) {x y : Fin v}
    (p : (G.induce A).Path x c) (q : (G.induce B).Path c y) (xA : x∈A) :
    Nonempty (G.Path x y) := by
  refine ⟨appendSimple p.liftInduced q.liftInduced ?_⟩
  intro a ha b hb eq
  have aa := Graph.inside_of_induced_walk G A xA p.isWalk a ha
  have bb := Graph.inside_of_induced_walk G B S.centerB q.isWalk b (List.mem_cons_of_mem _ hb)
  have e := S.common (eq ▸ aa) bb
  exact (List.nodup_cons.mp q.distinct).1 (e ▸ hb)

/-- Connectivity of each induced side on its own label set gives
connectivity of the root-identified union. -/
theorem SingleJoin.connected (S : SingleJoin G c A B)
    (a : ∀ x∈A, ∀ y∈A, Nonempty ((G.induce A).Path x y))
    (b : ∀ x∈B, ∀ y∈B, Nonempty ((G.induce B).Path x y)) : G.connected := by
  intro x y
  rcases S.covers x with xA | xB <;> rcases S.covers y with yA | yB
  · obtain ⟨p⟩ := a x xA y yA
    exact ⟨p.liftInduced⟩
  · obtain ⟨p⟩ := a x xA c S.centerA
    obtain ⟨q⟩ := b c S.centerB y yB
    exact S.connect_cross p q xA
  · obtain ⟨p⟩ := b x xB c S.centerB
    obtain ⟨q⟩ := a c S.centerA y yA
    exact S.swap.connect_cross p q xB
  · obtain ⟨p⟩ := b x xB y yB
    exact ⟨p.liftInduced⟩

end BHPT.SmallCore
