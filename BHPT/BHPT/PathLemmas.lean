module
public import BHPT.GraphLemmas

@[expose] public section

namespace BHPT.Graph

variable {v : Nat} {G : Graph v}

def endFrom (x : Fin v) : List (Fin v) → Fin v
  | [] => x
  | y :: ys => endFrom y ys

theorem getLast?_eq_endFrom (x : Fin v) (L : List (Fin v)) :
    (x::L).getLast? = some (endFrom x L) := by
  induction L generalizing x with
  | nil => rfl
  | cons z zs ih => rw [List.getLast?_cons_cons, ih]; rfl

theorem walk_append (x : Fin v) (A B : List (Fin v)) :
    G.walk x (A ++ B) ↔ G.walk x A ∧ G.walk (endFrom x A) B := by
  induction A generalizing x with
  | nil => simp [Graph.walk, endFrom]
  | cons z zs ih => simp [Graph.walk, endFrom, ih, and_assoc]

namespace Path

variable {x y z : Fin v}

theorem start_to_self_tail (p : G.Path x x) : p.tail = [] := by
  cases eq : p.tail with
  | nil => rfl
  | cons a A =>
    have h : (a::A).getLast? = some x := by simpa [eq] using p.endpoint
    obtain ⟨B,hB⟩ := List.getLast?_eq_some_iff.mp h
    have hx : x ∈ a :: A := by simp [hB]
    have hd : x ∉ a :: A := (List.nodup_cons.mp (by simpa [eq] using p.distinct)).1
    exact False.elim (hd hx)

def nil (x : Fin v) : G.Path x x :=
  ⟨[], trivial, rfl, by simp⟩

def single (h : G.Adj x y) : G.Path x y where
  tail := [y]
  isWalk := ⟨h,trivial⟩
  endpoint := rfl
  distinct := by
    have ne : x ≠ y := fun eq => G.adj_irrefl x (eq ▸ h)
    simpa using ne

def extend (p : G.Path x y) (h : G.Adj y z) (fresh : z ∉ x::p.tail) : G.Path x z where
  tail := p.tail ++ [z]
  isWalk := by
    have e : endFrom x p.tail = y :=
      Option.some.inj ((getLast?_eq_endFrom x p.tail).symm.trans p.endpoint)
    rw [walk_append,e]
    exact ⟨p.isWalk,h,trivial⟩
  endpoint := by
    change ((x::p.tail)++[z]).getLast? = some z
    rw [List.getLast?_append]
    rfl
  distinct := by
    change ((x::p.tail)++[z]).Nodup
    rw [List.nodup_append]
    refine ⟨p.distinct, by simp, ?_⟩
    intro a ha b hb eq
    have bz : b = z := by simpa using hb
    exact fresh ((eq.trans bz) ▸ ha)

def initial (p : G.Path x y) (A B : List (Fin v))
    (h : p.tail = A ++ B) (endA : (x::A).getLast? = some z) : G.Path x z where
  tail := A
  isWalk := by
    have hw := p.isWalk
    rw [h,walk_append] at hw
    exact hw.1
  endpoint := endA
  distinct := by
    have hd := p.distinct
    rw [h] at hd
    exact (List.nodup_append.mp hd).1

def suffix (p : G.Path x y) (A B : List (Fin v))
    (h : x :: p.tail = A ++ z :: B) : G.Path z y where
  tail := B
  isWalk := by
    cases A with
    | nil =>
      change x :: p.tail = z :: B at h
      obtain ⟨rfl,ht⟩ := List.cons.inj h
      exact ht ▸ p.isWalk
    | cons a A =>
      change x :: p.tail = a :: (A ++ z :: B) at h
      have hw := p.isWalk
      rw [(List.cons.inj h).2,walk_append] at hw
      exact hw.2.2
  endpoint := by
    have he := p.endpoint
    rw [h] at he
    simpa [getLast?_eq_endFrom] using he
  distinct := by
    have hd := p.distinct
    rw [h] at hd
    exact (List.nodup_append.mp hd).2.1

end Path

/-- In an acyclic graph, root paths to the two ends of an edge differ by
one final step. This is the combinatorial core of rooting the tree. -/
theorem adjacent_root_paths {r x y : Fin v}
    (acyclic : G.acyclic) (p : G.Path r x) (q : G.Path r y) (h : G.Adj x y) :
    q.tail = p.tail ++ [y] ∨ p.tail = q.tail ++ [x] := by
  classical
  by_cases fresh : y ∉ r::p.tail
  · exact .inl (acyclic q (p.extend h fresh))
  · have present : y ∈ r::p.tail := Classical.byContradiction fresh
    obtain ⟨A,B,eq⟩ := List.append_of_mem present
    have hb : B = [x] := acyclic (p.suffix A B eq) (Path.single (G.adj_symm h))
    subst B
    have hs : r::p.tail = (A++[y])++[x] := by simpa using eq
    cases e : A++[y] with
    | nil => simp at e
    | cons z C =>
      have er : r = z := (List.cons.inj (by simpa [e] using hs)).1
      subst z
      have ht : p.tail = C++[x] := by simpa [e] using hs
      have ey : (r::C).getLast? = some y := by rw [← e]; simp
      have hc : C = q.tail := acyclic (p.initial C [x] ht ey) q
      exact .inr (ht.trans (congrArg (fun X => X ++ [x]) hc))

end BHPT.Graph
