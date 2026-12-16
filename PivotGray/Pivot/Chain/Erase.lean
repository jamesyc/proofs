module
public import Pivot.Chain.Expansion

/-!
# Suppression of labels in a clockwise prefix

Neither of the two prescribed labels at a tail is ever erased.
At the first position the two ends of a listing may use the same
exit. A state using a nonexit separates their runs. The restoration
then preserves both ends, and restoring a first label supplies one
edge in every requested terminal clique simultaneously.
-/
@[expose] public section
namespace Pivot
open Line Detour
namespace Ring
variable {k : Nat} (P : Ring k)

noncomputable def prune (D : Fin (k+1) → Nat → Prop)
    (hl : ∀ i, ¬ D i (P.l i)) (hc : ∀ i, ¬ D i (P.c i)) : Ring k := by
  classical
  exact {
    G := { P.G with labels := fun i => (P.G.labels i).filter (fun a => decide (¬ D i a)) }
    l := P.l
    c := P.c
    size := P.size
    left := fun i => ⟨by simpa [hl] using (P.left i).1,(P.left i).2⟩
    forward := fun i h => ⟨by simpa [hc] using (P.forward i h).1,(P.forward i h).2⟩
    closing := fun i h => ⟨by simpa [hc] using (P.closing i h).1,(P.closing i h).2⟩
    diff := P.diff }

theorem prune_mem {D hl hc} (j : Fin (k+1)) (d : Nat) :
    d ∈ (P.prune D hl hc).G.labels j ↔ d ∈ P.G.labels j ∧ ¬ D j d := by
  classical
  simp only [prune,List.mem_filter,decide_eq_true_eq]

theorem prune_valid {D hl hc} (x : State (k+1)) :
    (P.prune D hl hc).G.Valid x ↔ P.G.Valid x ∧ ∀ j, ¬ D j (x j) := by
  constructor
  · rintro ⟨m,e⟩
    exact ⟨⟨fun i => ((P.prune_mem i _).mp (m i)).1,e⟩,
      fun i => ((P.prune_mem i _).mp (m i)).2⟩
  · rintro ⟨⟨m,e⟩,no⟩
    exact ⟨fun i => (P.prune_mem i _).mpr ⟨m i,no i⟩,e⟩

noncomputable def erase (i : Fin (k+1)) (b : Nat) (hl : b ≠ P.l i) (hc : b ≠ P.c i) :
    Ring k :=
  P.prune (fun j a => j = i ∧ a = b)
    (by rintro j ⟨rfl,e⟩; exact hl e.symm)
    (by rintro j ⟨rfl,e⟩; exact hc e.symm)

theorem erase_mem {i b hl hc} (j : Fin (k+1)) (d : Nat) :
    d ∈ (P.erase i b hl hc).G.labels j ↔ d ∈ P.G.labels j ∧ (j = i → d ≠ b) := by
  unfold erase
  rw [P.prune_mem]
  simp [not_and]

theorem erase_valid {i b hl hc} (x : State (k+1)) :
    (P.erase i b hl hc).G.Valid x ↔ P.G.Valid x ∧ x i ≠ b := by
  unfold erase
  rw [P.prune_valid]
  simp [not_and]

theorem valid_set {x : State (k+1)} (hx : P.G.Valid x) {i : Fin (k+1)} {b : Nat}
    (mb : b ∈ P.G.labels i) (eq : P.G.head i b = P.G.head i (x i)) :
    P.G.Valid (Chain.set x i b) := by
  have p : P.G.parent (Chain.set x i b) = P.G.parent x := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Net.parent,eq]
    · simp [Net.parent,Chain.set_other _ h]
  refine ⟨fun j => ?_,by rw [p]; exact hx.2⟩
  by_cases h : j = i
  · subst j; simpa
  · rw [Chain.set_other _ h]; exact hx.1 j

theorem copy_cover {i a b hl hc} (ha : a ∈ P.G.labels i) (hb : b ∈ P.G.labels i)
    (ne : a ≠ b) (eq : P.G.head i a = P.G.head i b) (z : State (k+1)) :
    (∃ x, (P.erase i b hl hc).G.Valid x ∧ Chain.copies i a b x z) ↔ P.G.Valid z := by
  constructor
  · rintro ⟨x,hx,t⟩
    have h := ((P.erase_valid _).mp hx).1
    rcases t with rfl | ⟨xa,rfl⟩
    · exact h
    · exact P.valid_set h hb (by rw [xa,eq])
  · intro hz
    by_cases zb : z i = b
    · have h := P.valid_set hz ha (by rw [zb,eq])
      exact ⟨_,(P.erase_valid _).mpr ⟨h,by simp [ne]⟩,.inr
        ⟨Chain.set_self _ _ _,by rw [← zb]; exact (Chain.set_twice _ _ _).symm⟩⟩
    · exact ⟨_,(P.erase_valid _).mpr ⟨hz,zb⟩,.inl rfl⟩

theorem restore_any {i a b hl hc} (ha : a ∈ P.G.labels i) (hb : b ∈ P.G.labels i)
    (ne : a ≠ b) (eq : P.G.head i a = P.G.head i b)
    (outside : ∃ x, P.G.Valid x ∧ x i ≠ a ∧ x i ≠ b)
    {u v} (path : Hamilton (P.erase i b hl hc).G.Valid Flip u v) :
    Hamilton P.G.Valid Flip u v := by
  obtain ⟨z,hz,n,m⟩ := outside
  obtain ⟨p,_⟩ := Chain.marked_copy path
    (fun x h => ((P.erase_valid x).mp h).2) ⟨z,(P.erase_valid z).mpr ⟨hz,m⟩,n⟩
  exact p.path.congr (P.copy_cover ha hb ne eq)

theorem restore {i a b hl hc} (ha : a ∈ P.G.labels i) (hb : b ∈ P.G.labels i)
    (ne : a ≠ b) (eq : P.G.head i a = P.G.head i b)
    (outside : ∃ x, P.G.Valid x ∧ x i ≠ a ∧ x i ≠ b)
    (path : Hamilton (P.erase i b hl hc).G.Valid Flip P.l P.E) :
    Hamilton P.G.Valid Flip P.l P.E := P.restore_any ha hb ne eq outside path

/-- Point inwards to a chosen exit. -/
def towards (j : Fin (k+1)) (e : Nat) (i : Fin (k+1)) :=
  if i.val < j.val then P.c i else if i = j then e else P.l i

theorem towards_valid {j : Fin (k+1)} {e : Nat} (he : Exit P.G j e) :
    P.G.Valid (P.towards j e) := by
  have own : P.G.parent (P.towards j e) j = none := by
    simp [Net.parent,towards,he.2]
  refine ⟨?_,?_⟩
  · intro i
    by_cases h : i.val < j.val
    · rw [towards,ite_eq_left h]; exact P.c_mem i
    · by_cases ij : i = j
      · subst i; simpa [towards] using he.1
      · rw [towards,ite_eq_right h,ite_eq_right ij]; exact (P.left _).1
  intro i
  suffices ∀ d, ∀ t : Fin (k+1), (j.val-t.val)+(t.val-j.val) ≤ d →
      Escapes (P.G.parent (P.towards j e)) t from this (k+1) i (by omega)
  intro d
  induction d with
  | zero =>
    intro t ht
    have et : t = j := Fin.ext (by omega)
    subst t; exact .exit own
  | succ d ih =>
    intro t ht
    by_cases et : t = j
    · subst t; exact .exit own
    by_cases lt : t.val < j.val
    · let s : Fin (k+1) := ⟨t.val+1,by omega⟩
      refine Escapes.step (j := s) ?_ (ih s (by simp [s]; omega))
      simp [Net.parent,towards,lt,(P.forward t (by omega)).2,
        rightHead,show t.val < k by omega,s]
    · let s : Fin (k+1) := ⟨t.val-1,by omega⟩
      refine Escapes.step (j := s) ?_ (ih s (by simp [s]; omega))
      simp [Net.parent,towards,lt,et,(P.left t).2,leftHead,show 0<t.val by omega,s]

theorem valid_E : P.G.Valid P.E := by
  rw [← P.break_eq]
  exact (first_valid _ P.exit_a _).mpr P.base.valid_right

theorem valid_l : P.G.Valid P.l := valid_left P.G P.left

theorem outside_exit {i : Fin (k+1)} {a b : Nat} (hl : b ≠ P.l i)
    (hc : b ≠ P.c i) {j : Fin (k+1)} {e : Nat} (hj : 0 < j.val) (he : Exit P.G j e) :
    ∃ x, P.G.Valid x ∧ x i ≠ a ∧ x i ≠ b := by
  by_cases l : P.l i = a
  · subst a
    by_cases z : i.val = 0
    · have h : P.towards j e i = P.c i := by simp [towards,z,hj]
      exact ⟨_,P.towards_valid he,by rw [h]; exact Ne.symm (P.diff i),
        by rw [h]; exact Ne.symm hc⟩
    · have h : P.E i = P.c i := by simp [E,firstBreak,z]
      exact ⟨_,P.valid_E,by rw [h]; exact Ne.symm (P.diff i),by rw [h]; exact Ne.symm hc⟩
  · exact ⟨_,P.valid_l,l,Ne.symm hl⟩

theorem outside_internal {i : Fin (k+1)} {a b : Nat} (hl : b ≠ P.l i)
    (hc : b ≠ P.c i) (internal : InternalExit P.G) :
    ∃ x, P.G.Valid x ∧ x i ≠ a ∧ x i ≠ b := by
  obtain ⟨j,hj,_,e,he⟩ := internal
  exact P.outside_exit hl hc hj he

/-- All requested horizontal cuts in one common order. -/
def MarkedOrder (M : Nat → Prop) (u v : State (k+1)) :=
  ∃ t : Tour P.G.Valid Flip u v, ∀ e, M e → t.Shows (P.K e)

theorem restore_first {a b hl hc} (ha : P.Usable a) (hb : b ∈ P.G.labels 0)
    (ne : a ≠ b) (eq : P.G.head 0 a = P.G.head 0 b)
    (outside : ∃ x, P.G.Valid x ∧ x 0 ≠ a ∧ x 0 ≠ b)
    {u v} (path : Hamilton (P.erase 0 b hl hc).G.Valid Flip u v) :
    P.MarkedOrder P.LastExit u v := by
  obtain ⟨z,hz,n,m⟩ := outside
  obtain ⟨t,marks⟩ := Chain.marked_copy path
    (fun x h => ((P.erase_valid x).mp h).2) ⟨z,(P.erase_valid z).mpr ⟨hz,m⟩,n⟩
  have cover := P.copy_cover (hl := hl) (hc := hc) ha.1 hb ne eq
  refine ⟨t.congr cover,?_⟩
  intro e he
  let x := addFirst a (P.rayTail e)
  have x0 : x 0 = a := addFirst_zero a _
  have rx : (P.erase 0 b hl hc).G.Valid x :=
    (P.erase_valid _).mpr ⟨P.ray_valid he ha,x0 ▸ ne⟩
  let y := Chain.set x 0 b
  have xy : x ≠ y := fun h => ne (x0.symm.trans ((congrFun h 0).trans (Chain.set_self _ _ _)))
  have seen := marks x rx x y (.inl rfl) (.inr ⟨x0,rfl⟩) xy
  apply (seen.mono ?_).congr cover
  intro v hv
  refine ⟨(cover v).mp ⟨x,rx,hv⟩,?_⟩
  intro i hi
  have i0 : i ≠ 0 := fun h => by subst i; contradiction
  have xi : x i = P.ray e i := by
    cases i using Fin.cases with
    | zero => contradiction
    | succ => exact addFirst_succ _ _ _
  rcases hv with rfl | ⟨_,rfl⟩
  · exact xi
  · rw [Chain.set_other _ i0]; exact xi

/-- Deletion of a set of supplementary first exits. -/
noncomputable def trim (D : Nat → Prop) (good : ∀ b, D b → P.ExtraFirst b) : Ring k :=
  P.prune (fun i v => i = 0 ∧ D v)
    (by rintro i ⟨rfl,h⟩; exact (good _ h).1 rfl)
    (by
      rintro i ⟨rfl,h⟩
      have e := (good _ h).2.2
      have hk := P.size
      rw [(P.forward _ (by simp; omega)).2] at e
      simp [rightHead,show 0 < k by omega] at e)

theorem trim_valid {D good} (x : State (k+1)) :
    (P.trim D good).G.Valid x ↔ P.G.Valid x ∧ ¬ D (x 0) := by
  unfold trim
  rw [P.prune_valid]
  simp [not_and]

theorem trim_mem {D good} (i : Fin (k+1)) (a : Nat) :
    a ∈ (P.trim D good).G.labels i ↔ a ∈ P.G.labels i ∧ (i = 0 → ¬ D a) := by
  unfold trim
  rw [P.prune_mem]
  simp [not_and]

theorem trim_exit {D good} (i : Fin (k+1)) (a : Nat) :
    Exit (P.trim D good).G i a ↔ Exit P.G i a ∧ (i = 0 → ¬ D a) := by
  simp only [Exit,P.trim_mem]
  exact and_assoc.trans (and_congr_right (fun _ => and_comm)) |>.trans and_assoc.symm

theorem trim_last {D good} (e : Nat) :
    (P.trim D good).LastExit e ↔ P.LastExit e := by
  have pos : Fin.last k ≠ 0 := by have := P.size; simp [Fin.ext_iff]; omega
  simp [LastExit,P.trim_exit,pos]

theorem trim_base {D good} : (P.trim D good).B.Valid = P.B.Valid := by
  funext x
  apply propext
  unfold B
  rw [← first_valid _ (P.trim D good).exit_a,← first_valid _ P.exit_a]
  rw [P.trim_valid]
  have notA : ¬ D P.a := fun h => (good _ h).1 rfl
  exact and_iff_left (by rw [addFirst_zero]; exact notA)

/-- A marked edge outside the restored runs survives with both literal
endpoints. Cut the reduced listing at that edge before expanding. -/
theorem restore_away {i a b hl hc} (ha : a ∈ P.G.labels i) (hb : b ∈ P.G.labels i)
    (ne : a ≠ b) (eq : P.G.head i a = P.G.head i b)
    {x y : State (k+1)} (nx : x i ≠ a) (ny : y i ≠ a)
    (path : Marked (P.erase i b hl hc).G.Valid Flip P.l P.E x y) :
    Marked P.G.Valid Flip P.l P.E x y := by
  obtain ⟨L,U,l,u,dis,mem,edge⟩ := path
  have ex := Chain.copy_expansion
    (S := (P.erase i b hl hc).G.Valid) (fun p h => ((P.erase_valid _).mp h).2) a
  have subL : ∀ x, L x → (P.erase i b hl hc).G.Valid x :=
    fun x hx => (mem x).mp (.inl hx)
  have subU : ∀ x, U x → (P.erase i b hl hc).G.Valid x :=
    fun x hx => (mem x).mp (.inr hx)
  have l' := (ex.sub subL).ends l Flip.symm Flip.symm
    (x := P.l) (y := x) (.inl rfl) (.inl rfl) (.inr (by simp [Chain.copies,nx]))
  have u' := (ex.sub subU).ends u Flip.symm Flip.symm
    (x := y) (y := P.E) (.inl rfl) (.inl rfl) (.inl (by simp [Chain.copies,ny]))
  refine ⟨_,_,l',u',?_,?_,edge⟩
  · rintro z ⟨s,hs,fs⟩ ⟨t,ht,ft⟩
    have same := ex.unique s (subL s hs) t (subU t ht) z fs ft
    subst t
    exact dis _ hs ht
  · intro z
    rw [← P.copy_cover (hl := hl) (hc := hc) ha hb ne eq]
    simp only [← mem,or_and_right,exists_or]

end Ring
end Pivot
