module
public import Pivot.Local.Departure

/-! # Lists in increasing order of the first departure -/
@[expose] public section
namespace Pivot.Line.Departure
variable {n k m : Nat}

private theorem soundRight (G : Line n) {r : State n} (hr : Right G r) :
    G.Valid r := by
  refine ⟨fun i => (hr i).1,fun i => ?_⟩
  suffices ∀ d : Nat, ∀ j : Fin n, n-j.val ≤ d → Escapes (G.parent r) j from
    this n i (by omega)
  intro d
  induction d with
  | zero => intro j; omega
  | succ d ih =>
    intro j hj
    by_cases h : j.val+1<n
    · let s : Fin n := ⟨j.val+1,h⟩
      exact Escapes.step (j := s) (by simp [Net.parent,(hr j).2,rightHead,h,s])
        (ih s (by simp only [s]; omega))
    · exact Escapes.exit (by simp [Net.parent,(hr j).2,rightHead,h])

section Block
variable {G : Line (k+1+m)} {l r p q : State (k+1+m)}
    {C : Fin (k+1+m) → Nat → Prop} {a : Nat}

private def fill (r : State (k+1+m)) (y : State m × Nat) :=
  (interval (k+1) m).paste (turn (k := k+1) (m := m) r y.2) y.1

private theorem fill_last (r : State (k+1+m)) (y : State m × Nat) :
    fill (k := k) r y ((Fin.last k).castAdd m) = y.2 := by
  change fill (k := k) r y ((interval (k+1) m).lo (Fin.last k)) = y.2
  rw [fill,Split.paste_lo]
  simp [turn]

private theorem fill_before (r : State (k+1+m)) (y : State m × Nat) (i : Fin (k+1+m))
    (h : i.val < k) : fill (k := k) r y i = r i := by
  let j : Fin (k+1) := ⟨i.val,by omega⟩
  have eq : i = (interval (k+1) m).lo j := rfl
  rw [eq,fill,Split.paste_lo]
  simp [turn,show j.val ≠ k by exact Nat.ne_of_lt h]

private theorem fill_restore (a : Nat) (p : State (k+1+m))
    (before : ∀ j : Fin (k+1+m), j.val < k → p j = r j) :
    fill (k := k) r (p ∘ Fin.natAdd (k+1),a) =
      Chain.set p ((Fin.last k).castAdd m) a := by
  let E := interval (k+1) m
  funext j
  by_cases early : j.val < k
  · rw [fill_before _ _ _ early,Chain.set_other _ (by simp [Fin.ext_iff]; omega)]
    exact (before j early).symm
  by_cases last : j.val = k
  · have eq : j = (Fin.last k).castAdd m := Fin.ext last
    rw [eq,fill_last,Chain.set_self]
  rcases E.onto j with ⟨i,rfl⟩|⟨i,rfl⟩
  · simp [E] at early last; omega
  · rw [Chain.set_other _ (by simp [E,Fin.ext_iff]; omega)]
    exact E.paste_hi _ _ i

private theorem fill_inj {x y : State m × Nat}
    (eq : fill (k := k) r x = fill (k := k) r y) : x = y := by
  refine Prod.ext ((interval (k+1) m).paste_inj eq).2 ?_
  simpa only [fill_last] using congrFun eq ((Fin.last k).castAdd m)

private theorem fill_step {x y : State m × Nat} (hr : StripAdj Flip x y) :
    Flip (fill (k := k) r x) (fill (k := k) r y) := by
  let E := interval (k+1) m
  rcases hr with ⟨e,h⟩|⟨h,e⟩
  · rw [fill,fill,h]
    exact E.flip_hi _ e
  · rw [fill,fill,h]
    apply E.flip_lo
    refine ⟨Fin.last k,by simpa [turn] using e,?_⟩
    intro j hj
    simp [turn,show j.val ≠ k from fun eq => hj (Fin.ext eq)]

theorem block_path (ih : ∀ j, j ≤ k+1+m → H j)
    (rule : ∀ j, j < k+1+m → InwardRule j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j) (nj : ¬ HasJump G)
    (src : Source G l r C ((Fin.last k).castAdd m) p)
    (tgt : Target G l r C ((Fin.last k).castAdd m) q)
    (ha : Allowed G r C ((Fin.last k).castAdd m) a) :
    ∃ b, Allowed G r C ((Fin.last k).castAdd m) b ∧
      Hamilton (Block G r C ((Fin.last k).castAdd m)) Flip
        (Chain.set p ((Fin.last k).castAdd m) a)
        (Chain.set q ((Fin.last k).castAdd m) b) := by
  let i := (Fin.last k).castAdd m
  let E := interval (k+1) m
  obtain ⟨X,_,mem⟩ := nodupSelect (G.labels i) (Allowed G r C i)
  have ok : ∀ b, b ∈ X ↔ Allowed G r C i b :=
    fun b => (mem b).trans ⟨fun h => h.2,fun h => ⟨h.1.1,h⟩⟩
  obtain ⟨b,hb,hp⟩ := (suffix_path ih rule hl hr ne nj src tgt).strip_from X ((ok a).mpr ha)
  refine ⟨b,(ok b).mp hb,?_⟩
  have ps := fill_restore (r := r) (k := k) (m := m) a p
    (fun j hj => src.before (show j.val ≤ i.val from Nat.le_of_lt hj))
  have qt := fill_restore (r := r) (k := k) (m := m) b q
    (fun j hj => tgt.before (show j.val ≤ i.val from Nat.le_of_lt hj))
  rw [← ps,← qt]
  apply hp.map (fill (k := k) r) (fun _ _ _ _ e => fill_inj e)
    (fun _ _ _ _ e => fill_step e)
  intro z
  constructor
  · rintro ⟨valid,dep,allow⟩
    have hv := (G.pasted_valid E (z ∘ E.lo) (z ∘ E.hi)).mp (by rw [E.paste_eta]; exact valid)
    refine ⟨(z ∘ E.hi,z i),⟨hv.1,(ok _).mpr allow⟩,?_⟩
    rw [show E.hi = Fin.natAdd (k+1) from rfl,fill_restore _ _ dep.1]
    funext j
    by_cases h : j = i
    · subst j; exact Chain.set_self _ _ _
    · exact Chain.set_other _ h _
  · rintro ⟨⟨x,d⟩,⟨hx,hd⟩,rfl⟩
    have allowed := (ok d).mp hd
    refine ⟨?_,⟨fun j hj => fill_before _ _ _ hj,?_⟩,?_⟩
    · apply (G.pasted_valid E _ _).mpr
      refine ⟨hx,soundRight _ (int_right_exit _ (fun j _ => hr j)
        (Nat.zero_lt_succ k) ?_ x)⟩
      have eq : lastPos (k+1) (Nat.zero_lt_succ k) = Fin.last k := by
        apply Fin.ext; simp [lastPos]
      rw [eq]; exact allowed.1
    · rw [fill_last]; exact allowed.2.1
    · rw [fill_last]; exact allowed

end Block

variable {G : Line n} {l r : State n} {C : Fin n → Nat → Prop}

theorem block (ih : ∀ j, j ≤ n → H j) (rule : ∀ j, j < n → InwardRule j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j) (nj : ¬ HasJump G)
    {i : Fin n} {p q : State n} {a : Nat} (src : Source G l r C i p)
    (tgt : Target G l r C i q) (ha : Allowed G r C i a) :
    ∃ b, Allowed G r C i b ∧ Hamilton (Block G r C i) Flip
      (Chain.set p i a) (Chain.set q i b) := by
  suffices ∀ k m, k+1+m=n → i.val=k → ∃ b, Allowed G r C i b ∧
      Hamilton (Block G r C i) Flip (Chain.set p i a) (Chain.set q i b) from
    this i.val (n-(i.val+1)) (by omega) rfl
  intro k m eq hi
  subst n
  have e : i = (Fin.last k).castAdd m := Fin.ext hi
  subst i; exact block_path ih rule hl hr ne nj src tgt ha

/-- List the sectors of a single colour, in increasing order of tail.
The preceding block may already have prescribed a nontrivial inward
state in the initial suffix. -/
theorem ordered (ih : ∀ j, j ≤ n → H j) (rule : ∀ j, j < n → InwardRule j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j) (nj : ¬ HasJump G)
    {i : Fin n} {p : State n} {a : Nat} (src : Source G l r C i p)
    (ha : Allowed G r C i a) :
    ∃ j b, Allowed G r C j b ∧ Hamilton (Segment G r C i) Flip
      (Chain.set p i a) (Chain.set r j b) := by
  suffices ∀ d, ∀ i : Fin n, n-i.val ≤ d → ∀ p a, Source G l r C i p →
      Allowed G r C i a → ∃ j b, Allowed G r C j b ∧ Hamilton (Segment G r C i) Flip
        (Chain.set p i a) (Chain.set r j b) from this n i (by omega) p a src ha
  intro d
  induction d with
  | zero => intro i; omega
  | succ d rec =>
    intro i hi p a src ha
    by_cases next : ∃ j : Fin n, i.val < j.val ∧ ∃ b, Allowed G r C j b
    · obtain ⟨j,⟨ij,b,hb⟩,min⟩ := minIndex _ next
      have tq : Target G l r C i (inward l r j b) := .inr ⟨j,b,ij,hb,rfl⟩
      obtain ⟨c,hc,first⟩ := block ih rule hl hr ne nj src tq ha
      obtain ⟨t,z,hz,rest⟩ := rec j (by omega) (ridge l r j) b (.inl rfl) hb
      have seam : Flip (Chain.set (inward l r j b) i c) (inward l r j b) :=
        flip_set (by rw [lower ij]; exact hc.2.1)
      refine ⟨t,z,hz,(first.join rest ?_ seam).congr ?_⟩
      · rintro x hx ⟨s,js,hs⟩
        have := hx.2.1.unique hs.2.1
        omega
      · intro x
        constructor
        · rintro (hx|⟨s,js,hs⟩)
          · exact ⟨i,Nat.le_refl _,hx⟩
          · exact ⟨s,by omega,hs⟩
        · rintro ⟨s,is',hs⟩
          by_cases eq : i = s
          · subst s; exact .inl hs
          · exact .inr ⟨s,min s ⟨by omega,_,hs.2.2⟩,hs⟩
    · obtain ⟨b,hb,path⟩ := block ih rule hl hr ne nj src (.inl rfl) ha
      refine ⟨i,b,hb,path.congr ?_⟩
      intro x
      constructor
      · exact fun hx => ⟨i,Nat.le_refl _,hx⟩
      · rintro ⟨s,is',hs⟩
        by_cases e : i = s
        · subst s; exact hs
        · exact (next ⟨s,by omega,_,hs.2.2⟩).elim

end Pivot.Line.Departure

