module
public import BHPT.PathCaseCrop

@[expose] public section

/-! Assemble real paid path pieces without introducing fictitious
edges at the joins. Used by D and the final three-edge chest run. -/

namespace BHPT.PathCase.Run

variable {v a b : Nat} {G H : Graph v}

def lift (R : Run G a) (sub : G.edges ⊆ H.edges) : Run H a where
  site := R.site
  inj := R.inj
  walk := fun x => by
    obtain ⟨e, he, ht⟩ := R.walk x
    exact ⟨e, sub he, ht⟩

@[simp] theorem lift_edge (R : Run G a) (sub : G.edges ⊆ H.edges) (x : Fin a) :
    (R.lift sub).edge x = R.edge x := rfl

@[simp] theorem lift_edges (R : Run G a) (sub : G.edges ⊆ H.edges) :
    (R.lift sub).edges = R.edges := by
  simp [edges]

def reverse (R : Run G a) : Run G a where
  site := fun x => R.site x.rev
  inj := fun h => Fin.rev_inj.mp (R.inj h)
  walk := fun x => by
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact G.adj_symm (R.walk x.rev)

theorem edge_ofDistinct_comm {x y : Fin v} (h : x ≠ y) :
    Edge.ofDistinct x y h = Edge.ofDistinct y x h.symm := by
  unfold Edge.ofDistinct
  have hval : x.val ≠ y.val := fun t => h (Fin.ext t)
  by_cases q : x.val < y.val
  · have q' : ¬y.val < x.val := by omega
    rw [dite_eq_left q, dite_eq_right q']
  · have q' : y.val < x.val := by omega
    rw [dite_eq_right q, dite_eq_left q']

private theorem edge_congr {x y x' y' : Fin v} (p : x ≠ y) (q : x' ≠ y')
    (a : x = x') (b : y = y') : Edge.ofDistinct x y p = Edge.ofDistinct x' y' q := by
  subst x'
  subst y'
  rfl

@[simp] theorem reverse_edge (R : Run G a) (i : Fin a) :
    R.reverse.edge i = R.edge i.rev := by
  change Edge.ofDistinct (R.site i.castSucc.rev) (R.site i.succ.rev) _ = R.edge i.rev
  have h : R.site i.rev.succ ≠ R.site i.rev.castSucc :=
    (Graph.adj_ne (R.walk i.rev)).symm
  exact (edge_congr _ h (congrArg R.site (Fin.rev_castSucc i))
    (congrArg R.site (Fin.rev_succ i))).trans (edge_ofDistinct_comm h)

theorem reverse_edges (R : Run G a) : R.reverse.edges.Perm R.edges := by
  apply (List.perm_ext_iff_of_nodup R.reverse.edges_distinct R.edges_distinct).mpr
  intro e
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨i.rev, List.mem_finRange _, (R.reverse_edge i).symm.trans eq⟩
  · intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨i.rev, List.mem_finRange _, by simpa using eq⟩

private def joinedSite (L : Run G a) (R : Run G b) (t : Fin (a+b+1)) : Fin v :=
  if h : t.val ≤ a then L.site ⟨t.val, by omega⟩
  else R.site ⟨t.val-a, by have ht := t.isLt; omega⟩

private theorem joined_left (L : Run G a) (R : Run G b) (t : Fin (a+b+1))
    (u : Fin (a+1)) (h : t.val = u.val) :
    joinedSite L R t = L.site u := by
  have q : t.val ≤ a := by have ht := u.isLt; omega
  rw [joinedSite, dite_eq_left q]
  exact congrArg L.site (Fin.ext h)

private theorem joined_right (L : Run G a) (R : Run G b) (t : Fin (a+b+1))
    (u : Fin (b+1)) (p : a < t.val) (h : t.val = a+u.val) :
    joinedSite L R t = R.site u := by
  have q : ¬t.val ≤ a := by omega
  rw [joinedSite, dite_eq_right q]
  exact congrArg R.site (Fin.ext (by change t.val-a=u.val; omega))

def append (L : Run G a) (R : Run G b) (joins : L.site (Fin.last a) = R.site 0)
    (apart : ∀ x : Fin (a+1), ∀ y : Fin (b+1), 0 < y.val → L.site x ≠ R.site y) :
    Run G (a+b) where
  site := joinedSite L R
  inj := by
    intro x y eq
    have hx := x.isLt
    have hy := y.isLt
    by_cases p : x.val ≤ a <;> by_cases q : y.val ≤ a
    · let l : Fin (a+1) := ⟨x.val, by omega⟩
      let r : Fin (a+1) := ⟨y.val, by omega⟩
      rw [joined_left L R x l rfl, joined_left L R y r rfl] at eq
      exact Fin.ext (congrArg (fun z : Fin (a+1) => z.val) (L.inj eq))
    · let l : Fin (a+1) := ⟨x.val, by omega⟩
      let r : Fin (b+1) := ⟨y.val-a, by omega⟩
      rw [joined_left L R x l rfl, joined_right L R y r (by omega) (by
        change y.val=a+(y.val-a)
        omega)] at eq
      exact False.elim (apart l r (by change 0<y.val-a; omega) eq)
    · let l : Fin (a+1) := ⟨y.val, by omega⟩
      let r : Fin (b+1) := ⟨x.val-a, by omega⟩
      rw [joined_left L R y l rfl, joined_right L R x r (by omega) (by
        change x.val=a+(x.val-a)
        omega)] at eq
      exact False.elim (apart l r (by change 0<x.val-a; omega) eq.symm)
    · let l : Fin (b+1) := ⟨x.val-a, by omega⟩
      let r : Fin (b+1) := ⟨y.val-a, by omega⟩
      rw [joined_right L R x l (by omega) (by change x.val=a+(x.val-a); omega),
        joined_right L R y r (by omega) (by change y.val=a+(y.val-a); omega)] at eq
      have e := congrArg (fun z : Fin (b+1) => z.val) (R.inj eq)
      change x.val-a=y.val-a at e
      exact Fin.ext (by omega)
  walk := by
    intro x
    have hx := x.isLt
    by_cases p : x.val < a
    · let y : Fin a := ⟨x.val,p⟩
      rw [joined_left L R x.castSucc y.castSucc rfl, joined_left L R x.succ y.succ rfl]
      exact L.walk y
    · let y : Fin b := ⟨x.val-a, by omega⟩
      rw [joined_right L R x.succ y.succ (by change a<x.val+1; omega) (by
        change x.val+1=a+(x.val-a+1)
        omega)]
      by_cases q : x.val=a
      · rw [joined_left L R x.castSucc (Fin.last a) q, joins]
        have e : (0 : Fin (b+1)) = y.castSucc := Fin.ext (by
          change 0=x.val-a
          omega)
        rw [e]
        exact R.walk y
      · rw [joined_right L R x.castSucc y.castSucc (by change a<x.val; omega) (by
          change x.val=a+(x.val-a)
          omega)]
        exact R.walk y

theorem append_edge_left (L : Run G a) (R : Run G b) (h apart) (i : Fin a) :
    (L.append R h apart).edge (i.castAdd b) = L.edge i := by
  unfold edge
  change Edge.ofDistinct (joinedSite L R (i.castAdd b).castSucc)
    (joinedSite L R (i.castAdd b).succ) _ = _
  simp only [joined_left L R (i.castAdd b).castSucc i.castSucc rfl,
    joined_left L R (i.castAdd b).succ i.succ rfl]

theorem append_edge_right (L : Run G a) (R : Run G b) (h apart) (i : Fin b) :
    (L.append R h apart).edge (Fin.natAdd a i) = R.edge i := by
  unfold edge
  change Edge.ofDistinct (joinedSite L R (Fin.natAdd a i).castSucc)
    (joinedSite L R (Fin.natAdd a i).succ) _ = _
  have e : (Fin.natAdd a i).succ.val = a+i.succ.val := Nat.add_assoc .. 
  apply edge_congr
  · by_cases z : i.val=0
    · rw [joined_left L R (Fin.natAdd a i).castSucc (Fin.last a) (by change a+i.val=a; omega), h]
      exact congrArg R.site (Fin.ext z.symm)
    · exact joined_right L R (Fin.natAdd a i).castSucc i.castSucc (by change a<a+i.val; omega) rfl
  · exact joined_right L R (Fin.natAdd a i).succ i.succ (by change a<a+i.val+1; omega) e

theorem append_edges (L : Run G a) (R : Run G b) (h apart) :
    (L.append R h apart).edges = L.edges ++ R.edges := by
  simp only [edges, List.finRange, List.map_ofFn, Function.comp_def]
  rw [List.ofFn_add]
  congr 1
  · exact congrArg List.ofFn (funext (L.append_edge_left R h apart))
  · exact congrArg List.ofFn (funext (L.append_edge_right R h apart))

end BHPT.PathCase.Run
