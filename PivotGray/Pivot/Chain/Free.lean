module
public import Pivot.Chain.JumpBase

/-! # Entering the closing sheet

On a one-ended line whose last vertex has no genuine exit, we can ask
that the first vertex at the end of the listing avoid the last vertex.
Thus changing the last choice to a closing step is legal.
-/
@[expose] public section
namespace Pivot.Line
variable {k m n : Nat}

/-- The first trajectory is safe independently of the last label. -/
def FreeFirst (G : Line n) (p : State n) : Prop :=
  ∀ y : State n, (∀ j : Fin n, j.val+1 < n → y j = p j) →
    ∀ i : Fin n, i.val = 0 → Escapes (G.parent y) i

theorem freeRight (G : Line (k+m)) {r : State (k+m)} (hr : Forward G r)
    (hk : 1 < k) (hm : 0 < m) {a : Nat}
    (ha : Exit G ((lastPos k (by omega)).castAdd m) a) (z : State m) :
    FreeFirst G ((interval k m).paste (turn (k := k) (m := m) r a) z) := by
  intro y eq i hi
  let D := interval k m
  have aux : ∀ d, ∀ j : Fin k, k - j.val ≤ d → Escapes (G.parent y) (D.lo j) := by
    intro d
    induction d with
    | zero => intro j; omega
    | succ d ih =>
      intro j hj
      have ey := eq (D.lo j) (by simp [D]; omega)
      rw [D.paste_lo,turn] at ey
      by_cases e : j.val+1=k
      · have ej := (lastPos_unique (by omega : 0 < k)).mp e
        rw [ite_eq_left e] at ey
        apply Escapes.exit
        rw [Net.parent,ey,ej]
        exact ha.2
      · rw [ite_eq_right e] at ey
        have ht : j.val+1 < k := by omega
        refine Escapes.step (j := D.lo ⟨j.val+1,ht⟩) ?_ (ih _ (by simp; omega))
        rw [Net.parent,ey]
        exact (hr _ (by simp [D]; omega)).2.trans (right_lo j ht)
  let j : Fin k := ⟨0,by omega⟩
  rw [show i = D.lo j from Fin.ext hi]
  exact aux k j (by omega)

theorem freeSplit (G : Line (k+m)) {l r : State (k+m)}
    (h : ∀ j, j ≤ k+m → H j) (hl : Left G l) (hr : Forward G r)
    (hk : 1 < k) (hm : 0 < m) {a : Nat}
    (ha : Exit G ((lastPos k (by omega)).castAdd m) a) :
    ∃ w, FreeFirst G w ∧ Hamilton G.Valid Flip l w := by
  let D := interval k m
  obtain ⟨t,p⟩ := oneEndedA (n := m) (fun j hj => h j (by omega))
    (G.exterior D) _ _ (ext_left G hl) (ext_forward G hr)
  obtain ⟨w,hw,q⟩ := G.snake D p
    (fun y _ => prefixLists G hl hr hk ha (h k (by omega)) y)
  rw [show D.paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd k) = l from D.paste_eta l] at q
  refine ⟨_,?_,q⟩
  rcases hw with hw | hw
  · rw [hw]
    intro y eq i hi
    let j : Fin k := ⟨0,by omega⟩
    have e : i = D.lo j := Fin.ext hi
    apply Escapes.exit
    rw [Net.parent,eq i (by omega),e,D.paste_lo]
    exact (hl _).2.trans (by simp [D,leftHead,j])
  · rw [hw]
    exact freeRight G hr hk hm ha t

theorem oneEndedFree (G : Line n) {l r : State n} (hn : 1 < n)
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hr : Forward G r)
    (no : ∀ i : Fin n, i.val+1=n → ∀ a, ¬ Exit G i a) :
    ∃ w, FreeFirst G w ∧ Hamilton G.Valid Flip l w := by
  by_cases first : onlyFirst G
  · obtain ⟨w,p⟩ := oneEndedA h G l r hl hr
    obtain ⟨j,ex⟩ := hasExit G p.ends.2 ⟨0,by omega⟩
    have hj := first j _ ex
    refine ⟨w,?_,p⟩
    intro y eq i hi
    have e : i = j := Fin.ext (hi.trans hj.symm)
    exact .exit (by rw [Net.parent,e,eq j (by omega),ex.2])
  obtain ⟨k,hk,hkn,a,ha⟩ := findCut G first
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le hkn
  subst n
  by_cases e : m = 0
  · exact False.elim (no _ (by simp; omega) a ha)
  · exact freeSplit G h hl hr hk (by omega) ha

/-- Remove a label without requiring two baseline arcs. -/
def exclude (G : Line n) (i : Fin n) (a : Nat) : Line n where
  labels j := if j = i then (G.labels j).filter (· != a) else G.labels j
  head := G.head

theorem exclude_mem (G : Line n) (i : Fin n) (a : Nat) (j : Fin n) (b : Nat) :
    b ∈ (exclude G i a).labels j ↔ b ∈ G.labels j ∧ (j = i → b ≠ a) := by
  by_cases e : j = i <;> simp [exclude,e]

theorem exclude_valid (G : Line n) (i : Fin n) (a : Nat) (z : State n) :
    (exclude G i a).Valid z ↔ G.Valid z ∧ z i ≠ a := by
  constructor
  · intro h
    exact ⟨⟨fun j => ((exclude_mem _ _ _ j _).mp (h.1 j)).1,h.2⟩,
      ((exclude_mem _ _ _ i _).mp (h.1 i)).2 rfl⟩
  · rintro ⟨h,ne⟩
    exact ⟨fun j => (exclude_mem _ _ _ j _).mpr ⟨h.1 j,by rintro rfl; exact ne⟩,h.2⟩

theorem enterClosing (G : Line n) {l c : State n} (hn : 1 < n)
    (h : ∀ j, j ≤ n → H j) (hl : Left G l) (hf : Forward G c) (hc : Closing G c)
    (diff : ∀ i, l i ≠ c i) (no : ∀ i : Fin n, i.val+1=n → ∀ a, ¬ Exit G i a) :
    let i := lastPos n (by omega)
    ∃ u v, G.Valid v ∧ v i = c i ∧ Flip u v ∧
      Hamilton (fun z => G.Valid z ∧ z i ≠ c i) Flip l u := by
  let i := lastPos n (by omega)
  let P := exclude G i (c i)
  have hi : i.val + 1 = n := lastPos_spec _
  have hp : Left P l := by
    intro j
    exact ⟨(exclude_mem G i _ _ _).mpr ⟨(hl _).1,by rintro rfl; exact diff _⟩,(hl _).2⟩
  have hq : Forward P c := by
    intro j hj
    exact ⟨(exclude_mem G i _ _ _).mpr ⟨(hf j hj).1,by intro e; subst j; omega⟩,(hf j hj).2⟩
  have nr : ∀ j : Fin n, j.val+1=n → ∀ a, ¬ Exit P j a := by
    intro j hj a ex
    exact no j hj a ⟨((exclude_mem G i _ _ _).mp ex.1).1,ex.2⟩
  obtain ⟨u,free,path⟩ := oneEndedFree P hn h hp hq nr
  have p := path.congr (exclude_valid G i (c i))
  let v := Chain.set u i (c i)
  have vi : v i = c i := Chain.set_self _ _ _
  have ve : ∀ j, j ≠ i → v j = u j := fun j hj => Chain.set_other u hj _
  have safe : Escapes (G.parent v) i :=
    .step (j := ⟨0,by omega⟩) (by rw [Net.parent,vi,(hc _ hi).2])
      (free v (fun j hj => ve j (by intro e; subst j; omega)) _ rfl)
  refine ⟨u,v,⟨?_,?_⟩,vi,⟨i,by rw [vi]; exact p.ends.2.2,
    fun j hj => (ve j hj).symm⟩,p⟩
  · intro j
    by_cases e : j = i
    · subst j; rw [vi]; exact (hc _ hi).1
    · rw [ve j e]; exact p.ends.2.1.1 _
  · intro j
    exact Escapes.reroute (fun t ht => by simp only [Net.parent,ve t ht]) safe (p.ends.2.1.2 j)

end Pivot.Line
