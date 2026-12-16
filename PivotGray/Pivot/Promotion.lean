module
public import Pivot.Segment
public import Pivot.Chain.Small

/-!
# Reduction to augmented lines

As in §1.2, the induction needs no restriction on the blocks. Select a
nonroot vertex adjacent to a root. If its choice is forced, erase that
single parent. Otherwise the path along an alternative forest supplies
a segment between old roots, possibly the same root. Each recursive call
increases the root set, and every requested line fits inside the original
set of nonroots.
-/

@[expose] public section
namespace Pivot.Graph
variable {n m : Nat} {G : Graph n} {R : Fin n → Prop}
         {f q : Fin n → Fin n} {x y : Fin n}

/-- All nonroots occur in a given list; no assumption of exactness is needed. -/
def Covers (pending : List (Fin n)) (R : Fin n → Prop) : Prop :=
  ∀ x, ¬ R x → x ∈ pending

theorem Segment.size (P : Segment G R m) {pending : List (Fin n)}
    (cover : Covers pending R) : m ≤ pending.length := by
  have nd : (List.ofFn P.v).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij bad
    simp only [List.getElem_ofFn] at bad
    have h := congrArg Fin.val (P.inj _ _ bad)
    exact (Nat.ne_of_lt hij) h
  have sub : List.ofFn P.v ⊆ pending := by
    intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact cover _ (P.fresh i)
  simpa using nd.length_le_of_subset sub

def addRoot (R : Fin n → Prop) (x u : Fin n) : Prop := R u ∨ u = x

def insertParent (x y : Fin n) (q : Fin n → Fin n) (u : Fin n) :=
  if u = x then y else q u

theorem insert_valid (nx : ¬ R x) (hy : R y) (edge : G.adj x y)
    (hq : G.Forest (addRoot R x) q) :
    G.Forest R (insertParent x y q) := by
  have away : ∀ u, ¬ addRoot R x u → q u = insertParent x y q u := by
    intro u hu
    have ne : u ≠ x := fun eq => hu (.inr eq)
    simp [insertParent, ne]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have ne : u ≠ x := fun eq => nx (eq ▸ hu)
    simpa [insertParent, ne] using hq.fixed u (.inl hu)
  · intro u hu
    by_cases eq : u = x
    · subst u
      simpa [insertParent] using edge
    · have h : ¬ addRoot R x u := fun hx => hx.elim hu eq
      rw [← away _ h]
      exact hq.edge _ h
  · intro u
    obtain ⟨z, hz⟩ := hq.terminates u
    apply hz.prepend (fun _ hr => .inl hr) away
    rcases hz.terminal with hr | rfl
    · exact ⟨_, .stop hr⟩
    · exact ⟨y, .step nx (by simpa [insertParent] using
        (Route.stop (f := insertParent _ y q) hy))⟩

theorem erase_insert (hq : G.Forest (addRoot R x) q) (y : Fin n) :
    erase (addRoot R x) (insertParent x y q) = q := by
  funext u
  by_cases hu : addRoot R x u
  · simp [erase, hu, hq.fixed u hu]
  · have ne : u ≠ x := fun eq => hu (.inr eq)
    simp [erase, hu, insertParent, ne]

theorem insert_erase (hf : G.Forest R f) (x : Fin n) :
    insertParent x (f x) (erase (addRoot R x) f) = f := by
  funext u
  by_cases eq : u = x
  · simp [insertParent, eq]
  · by_cases root : R u
    · simp [insertParent, eq, erase, addRoot, root, hf.fixed u root]
    · simp [insertParent, eq, erase, addRoot, root]

theorem insert_flip {q' : Fin n → Fin n}
    (hq : G.Forest (addRoot R x) q) (hq' : G.Forest (addRoot R x) q')
    (flip : Flip q q') : Flip (insertParent x y q) (insertParent x y q') := by
  obtain ⟨u, ne, agree⟩ := flip
  have ux : u ≠ x := fun e => ne ((hq.fixed _ (.inr e)).trans (hq'.fixed _ (.inr e)).symm)
  exact ⟨u, by simpa [insertParent, ux] using ne,
    fun w hw => by simp [insertParent, agree w hw]⟩

theorem forced (nx : ¬ R x) (hy : R y) (edge : G.adj x y)
    (unique : ∀ f, G.Forest R f → f x = y)
    (outside : G.Codes (addRoot R x)) : G.Codes R := by
  obtain ⟨u, v, h⟩ := outside
  refine ⟨_, _, h.map (insertParent x y) ?_ ?_ ?_⟩
  · intro f hf g hg eq
    exact (erase_insert hf y).symm.trans
      ((congrArg (erase (addRoot R x)) eq).trans (erase_insert hg y))
  · exact fun _ hf _ hg => insert_flip hf hg
  · intro f
    constructor
    · intro hf
      refine ⟨erase (addRoot R x) f, hf.erase (fun _ hr => .inl hr), ?_⟩
      rw [← unique f hf]
      exact insert_erase hf x
    · rintro ⟨q, hq, rfl⟩
      exact insert_valid nx hy edge hq

theorem allRoots (hf : G.Forest R f) (full : ∀ u, R u) : G.Codes R := by
  refine ⟨f, f, (Hamilton.singleton f Flip).congr ?_⟩
  intro g
  constructor
  · rintro rfl; exact hf
  · intro hg
    exact funext (fun x => (hg.fixed _ (full x)).trans (hf.fixed _ (full x)).symm)

theorem codesFrom (bound : Nat) (line : ∀ m, m ≤ bound → H m)
    (pending : List (Fin n)) (small : pending.length ≤ bound)
    (cover : Covers pending R) (hf : G.Forest R f) : G.Codes R := by
  induction bound generalizing pending R f with
  | zero =>
    apply allRoots hf
    intro x
    by_cases root : R x
    · exact root
    · have h := List.length_pos_of_mem (cover x root)
      omega
  | succ bound ih =>
    by_cases full : ∀ u, R u
    · exact allRoots hf full
    obtain ⟨u, hu⟩ := Classical.not_forall.mp full
    obtain ⟨z, hz⟩ := hf.terminates u
    obtain ⟨x, nx, root⟩ := near_root hz hu
    have remove : ∀ S, (∀ w, R w → S w) → S x → G.Codes S := by
      intro S sub sx
      apply ih (fun k hk => line k (by omega)) (pending.erase x) _ _ (hf.erase sub)
      · rw [List.length_erase_of_mem (cover x nx)]; omega
      · intro w nw
        have ne : w ≠ x := fun eq => nw (eq.symm ▸ sx)
        exact (List.mem_erase_of_ne ne).mpr (cover w (fun hr => nw (sub _ hr)))
    by_cases unique : ∀ g, G.Forest R g → g x = f x
    · exact forced nx root (hf.edge _ nx) unique
        (remove (addRoot R x) (fun _ hr => .inl hr) (.inr rfl))
    · obtain ⟨g, hg⟩ := Classical.not_forall.mp unique
      obtain ⟨vg, ne⟩ := Classical.not_imp.mp hg
      obtain ⟨m, P, i, hi⟩ := exists_segment vg nx root (hf.edge _ nx) ne
      exact P.promote (line m (Nat.le_trans (P.size cover) small))
        (remove P.roots P.old (.inr ⟨i, hi⟩))

/-- Only line sizes strictly below the number of graph vertices occur. -/
theorem forestCodes (line : ∀ m, m < n → H m) (r : Fin n) (hr : R r)
    (some : ∃ f, G.Forest R f) : G.Codes R := by
  obtain ⟨f, hf⟩ := some
  have pos := r.isLt
  apply codesFrom (n-1) (fun m hm => line m (by omega))
    ((List.finRange n).erase r) _ _ hf
  · rw [List.length_erase_of_mem (List.mem_finRange r), List.length_finRange]
    exact Nat.le_refl _
  · intro w hw
    have ne : w ≠ r := fun eq => hw (eq.symm ▸ hr)
    exact (List.mem_erase_of_ne ne).mpr (List.mem_finRange _)

/-- Parent-switch Gray code for a graph rooted at any chosen vertex. -/
theorem rootedCodes (line : ∀ m, m < n → H m) (r : Fin n) (conn : Connected G.adj) :
    G.Codes (· = r) :=
  forestCodes line r rfl (connectedForest r conn)

/-- Undirected pivot Gray code under the finite line hypothesis. -/
theorem treeCodes (line : ∀ m, m < n → H m) (r : Fin n) (conn : Connected G.adj) :
    ∃ T U, Hamilton G.SpanningTree Exchange T U :=
  fromCodes (rootedCodes line r conn)

/-- An unconditional application of the small-line theorems. -/
theorem smallGraph (small : n ≤ 3) (r : Fin n) (conn : Connected G.adj) :
    ∃ T U, Hamilton G.SpanningTree Exchange T U :=
  treeCodes (fun m hm => small_line m (by omega)) r conn

end Pivot.Graph

namespace Pivot

/-- The reduction from the two-endpoint augmented-line assertion to
the Hamilton path question for undirected spanning trees. -/
theorem spanningTreeGrayCodeOfLine (line : LineTheorem) {n : Nat} (G : Graph n)
    (root : Fin n) (conn : Graph.Connected G.adj) :
    ∃ T U, Hamilton G.SpanningTree Graph.Exchange T U :=
  Graph.treeCodes (fun m _ => line m) root conn

end Pivot
