module
public import BHPT.Traversal
public import BHPT.Padding

@[expose] public section

namespace BHPT.Graph

variable {v : Nat}

private theorem finite_maximum (P : Nat → Prop) (bound : Nat)
    (nonempty : ∃ k, P k) (h : ∀ k, P k → k ≤ bound) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  classical
  induction bound with
  | zero =>
    obtain ⟨k,hk⟩ := nonempty
    have h0 : k = 0 := by have := h k hk; omega
    exact ⟨k,hk,fun j hj => h0 ▸ h j hj⟩
  | succ b ih =>
    by_cases hb : P (b+1)
    · exact ⟨b+1,hb,h⟩
    · exact ih (fun k hk => by
        have hl := h k hk
        have hne : k ≠ b+1 := fun eq => hb (eq ▸ hk)
        omega)

structure LongestPath (G : Graph v) (L : List (Fin v)) where
  start : Fin v
  finish : Fin v
  path : (G.induce L).Path start finish
  startMem : start ∈ L
  maximal : ∀ a ∈ L, ∀ b (p : (G.induce L).Path a b), p.tail.length ≤ path.tail.length

theorem longest_exists (G : Graph v) {L : List (Fin v)} (hne : L ≠ []) :
    Nonempty (LongestPath G L) := by
  let S (k : Nat) := ∃ a ∈ L, ∃ b, ∃ p : (G.induce L).Path a b, p.tail.length = k
  have nonempty : ∃ k, S k := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil L hne
    exact ⟨0,a,ha,a,Path.nil a,rfl⟩
  have bound (k : Nat) (hk : S k) : k ≤ v := by
    obtain ⟨a,ha,b,p,hp⟩ := hk
    have h := p.vertices_le
    omega
  obtain ⟨k,⟨a,ha,b,p,hp⟩,maximal⟩ := finite_maximum S v nonempty bound
  exact ⟨⟨a,b,p,ha,fun x hx y q => hp.symm ▸ maximal _ ⟨x,hx,y,q,rfl⟩⟩⟩

namespace LongestPath

variable {G : Graph v} {L : List (Fin v)}

def vertices (M : LongestPath G L) := M.start :: M.path.tail

theorem inside (M : LongestPath G L) : ∀ x ∈ M.vertices, x ∈ L :=
  G.inside_of_induced_walk L M.startMem M.path.isWalk

/-- A longest path in a maximum-degree-two induced graph is closed:
its two ends cannot be extended, and its internal vertices have used
both of their neighbors. -/
theorem closed (M : LongestPath G L)
    (small : ∀ x ∈ L, (G.induce L).degree x ≤ 2)
    {x y : Fin v} (hx : x ∈ M.vertices) (hy : y ∈ L)
    (adj : (G.induce L).Adj x y) : y ∈ M.vertices := by
  classical
  apply Classical.byContradiction
  intro fresh
  have xin := M.inside x hx
  obtain ⟨A,B,eq⟩ := List.append_of_mem hx
  cases A with
  | nil =>
    change M.start :: M.path.tail = x :: B at eq
    have ex : M.start = x := (List.cons.inj eq).1
    subst x
    let q := M.path.prepend ((G.induce L).adj_symm adj) fresh
    have h := M.maximal y hy M.finish q
    change M.path.tail.length+1 ≤ M.path.tail.length at h
    omega
  | cons a A =>
    cases B with
    | nil =>
      have e : x = M.finish := by
        have h := M.path.endpoint
        change M.vertices.getLast? = some M.finish at h
        rw [eq,List.getLast?_append] at h
        simpa using h
      subst x
      let q := M.path.extend adj fresh
      have h := M.maximal M.start M.startMem y q
      change (M.path.tail++[y]).length ≤ M.path.tail.length at h
      simp at h
      omega
    | cons b B =>
      let A' := (a::A).dropLast
      let z := (a::A).getLast (by simp)
      have ha : a::A = A' ++ [z] := (List.dropLast_concat_getLast (by simp)).symm
      have htail : M.vertices = A' ++ z :: x :: b :: B := by
        rw [ha] at eq
        simpa only [List.append_assoc,List.singleton_append] using eq
      let p := M.path.suffix A' (x::b::B) htail
      have h₁ : (G.induce L).Adj x z := (G.induce L).adj_symm p.isWalk.1
      have h₂ : (G.induce L).Adj x b := p.isWalk.2.1
      have hzb : z ≠ b := by
        intro e
        have hn := (List.nodup_cons.mp p.distinct).1
        have hb : b ∈ x::b::B := by simp
        exact hn (e.symm ▸ hb)
      have hz : z ∈ M.vertices := by rw [htail]; simp
      have hb : b ∈ M.vertices := by rw [htail]; simp
      have hzy : z ≠ y := fun e => fresh (e ▸ hz)
      have hby : b ≠ y := fun e => fresh (e ▸ hb)
      have hd := (G.induce L).degree_three_of_distinct_neighbors h₁ h₂ adj hzb hzy hby
      have hs := small x xin
      omega

end LongestPath

end BHPT.Graph
