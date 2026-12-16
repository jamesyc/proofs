module
public import Pivot.Chain.Types

/-!
# Omitting the last copy

Lift the reverse of the reduced path after cutting off its first
vertex. Both orientations of the cut are allowed. This also gives a
listing with a specified alternate right label in penultimate position.
-/
@[expose] public section
namespace Pivot
namespace Chain
variable {n : Nat} (C : Chain n) {i : Fin n} {b : Nat}

theorem copy_expansion {S : State n → Prop}
    (avoid : ∀ p, S p → p i ≠ b) (a : Nat) :
    Fibre.Expansion S Flip (copies i a b) Flip where
  unique _ hp _ hq _ hx hy := copy_unique (avoid _ hp) (avoid _ hq) hx hy
  row _ hp _ hx := copy_row (avoid _ hp) hx
  next _ _ _ hq pq _ hx := copy_next (avoid _ hq) pq hx

theorem copy_cover {hl hr} (hb : b ∈ C.labels i) (eq : C.head i (C.right i) = C.head i b)
    (z : State n) :
    (∃ p, (C.erase i b hl hr).Valid p ∧ copies i (C.right i) b p z) ↔ C.Valid z := by
  constructor
  · rintro ⟨p,hp,hz⟩
    have v := ((C.valid_erase _).mp hp).1
    rcases hz with rfl | ⟨e,rfl⟩
    · exact v
    · exact C.valid_set v hb (by rw [e,eq])
  · intro hz
    by_cases alt : z i = b
    · have pv := C.valid_set hz (C.right_mem i) (by rw [alt,eq])
      exact ⟨set z i (C.right i),(C.valid_erase _).mpr ⟨pv,by simp [Ne.symm hr]⟩,
        .inr ⟨set_self _ _ _,by rw [← alt]; exact (set_twice z i _).symm⟩⟩
    · exact ⟨z,(C.valid_erase _).mpr ⟨hz,alt⟩,.inl rfl⟩

theorem open_double (h : H n) (hb : b ∈ C.labels i) (hl : b ≠ C.left i)
    (hr : b ≠ C.right i) (eq : C.head i (C.right i) = C.head i b)
    {x : State n} (hx : copies i (C.right i) b C.right x) :
    Hamilton (fun z => C.Valid z ∧ (copies i (C.right i) b C.right z → z = x))
      Flip C.left x := by
  let D := C.erase i b hl hr
  let T := fun p => D.Valid p ∧ p ≠ C.right
  have path : Hamilton D.Valid Flip C.right C.left := (h D).rev Flip.symm
  have ne : C.right ≠ C.left := fun e => C.diff i (congrFun e.symm i)
  obtain ⟨w,step,rest⟩ := path.uncons ne
  have avoid : ∀ p, T p → p i ≠ b :=
    fun p hp => ((C.valid_erase _).mp hp.1).2
  obtain ⟨w',hw',edge⟩ := copy_next (avoid w rest.ends.1) step hx
  obtain ⟨z,hz,hp⟩ := (copy_expansion avoid (C.right i)).lift rest hw'
  have ez : z = C.left := by simpa [copies,C.diff i] using hz
  subst z
  have uni : ∀ p, T p → ∀ y, copies i (C.right i) b p y →
      ¬ copies i (C.right i) b C.right y := by
    intro p ht y py ry
    exact ht.2 (copy_unique (avoid _ ht) (Ne.symm hr) py ry)
  have out := (Hamilton.singleton x Flip).join hp
    (by rintro _ rfl ⟨p,hp,e⟩; exact uni _ hp _ e hx) edge
  apply (out.rev Flip.symm).congr
  intro z
  constructor
  · rintro (rfl | ⟨p,hp,py⟩)
    · exact ⟨(C.copy_cover (hl := hl) (hr := hr) hb eq _).mp ⟨_,path.ends.1,hx⟩,
        fun _ => rfl⟩
    · exact ⟨(C.copy_cover (hl := hl) (hr := hr) hb eq _).mp ⟨p,hp.1,py⟩,
        fun h => (uni _ hp _ py h).elim⟩
  · rintro ⟨hv,one⟩
    obtain ⟨p,hp,py⟩ := (C.copy_cover (hl := hl) (hr := hr) hb eq z).mpr hv
    by_cases e : p = C.right
    · subst p; exact .inl (one py)
    · exact .inr ⟨_,⟨hp,e⟩,py⟩

theorem omit_alt (h : H n) (hb : b ∈ C.labels i) (hl : b ≠ C.left i)
    (hr : b ≠ C.right i) (eq : C.head i (C.right i) = C.head i b) :
    Hamilton (fun z => C.Valid z ∧ z ≠ set C.right i b) Flip C.left C.right := by
  apply (C.open_double h hb hl hr eq (x := C.right) (.inl rfl)).congr
  intro z
  apply and_congr_right
  intro _
  constructor
  · intro uniq e
    have ht := uniq (.inr ⟨rfl,e⟩)
    exact hr (by simpa using congrFun (e.symm.trans ht) i)
  · rintro ne (eq | ⟨_,eq⟩)
    · exact eq
    · exact (ne eq).elim

theorem omit_right (h : H n) (hb : b ∈ C.labels i) (hl : b ≠ C.left i)
    (hr : b ≠ C.right i) (eq : C.head i (C.right i) = C.head i b) :
    Hamilton (fun z => C.Valid z ∧ z ≠ C.right) Flip C.left (set C.right i b) := by
  apply (C.open_double h hb hl hr eq (.inr ⟨rfl,rfl⟩)).congr
  intro z
  apply and_congr_right
  intro _
  constructor
  · intro uniq e
    have ht := uniq (.inl e)
    exact hr (by simpa using congrFun (ht.symm.trans e) i)
  · rintro ne (eq | ⟨_,eq⟩)
    · exact (ne eq).elim
    · exact eq

theorem penultimate (h : H n) (hb : b ∈ C.labels i) (hl : b ≠ C.left i)
    (hr : b ≠ C.right i) (eq : C.head i (C.right i) = C.head i b) :
    Marked C.Valid Flip C.left C.right (set C.right i b) C.right := by
  have hp := C.omit_right h hb hl hr eq
  have e : Flip (set C.right i b) C.right :=
    ⟨i,by simpa,fun _ hj => set_other _ hj _⟩
  apply (hp.markJoin (Hamilton.singleton _ Flip)
    (by rintro _ ⟨_,n⟩ rfl; exact n rfl) e).congr
  intro z
  by_cases h : z = C.right
  · subst z; simp [C.valid_right]
  · simp [h]

end Chain
namespace Ring
open Line
variable {k : Nat} (P : Ring k)

def last : Fin k := lastPos k (by have := P.size; omega)

@[simp] theorem last_succ : P.last.succ = Fin.last k := by
  apply Fin.ext
  exact lastPos_spec (n := k) (by have := P.size; omega)

theorem rayTail_eq (e : Nat) : P.rayTail e = Chain.set P.R P.last e := by
  funext i
  by_cases h : i = P.last
  · subst i; simp [rayTail]
  · have hn : i.succ ≠ Fin.last k := fun eq =>
      h (Fin.succ_inj.mp (eq.trans P.last_succ.symm))
    simp only [rayTail,Function.comp_apply,ray,Chain.set_other _ h,
      Chain.set_other _ hn,R]

theorem K_first (e b : Nat) (y : State k) :
    P.K e (addFirst b y) ↔ P.G.Valid (addFirst b y) ∧ y = P.rayTail e := by
  refine and_congr_right ?_
  intro _
  constructor
  · intro h
    funext i
    exact (addFirst_succ b y i).symm.trans (h i.succ (by simp))
  · rintro rfl i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ => exact addFirst_succ _ _ _

theorem terminal_copy {e : Nat} (he : P.LastExit e) :
    e ∈ P.base.labels P.last ∧ e ≠ P.base.left P.last ∧ e ≠ P.base.right P.last ∧
    P.base.head P.last (P.base.right P.last) = P.base.head P.last e := by
  have hk := P.size
  have lc := (P.left (Fin.last k)).2
  have rc := (P.closing (Fin.last k) (by simp)).2
  have right : P.G.head (Fin.last k) (P.c (Fin.last k)) = some 0 := rc
  refine ⟨?_,?_,?_,?_⟩
  · change e ∈ P.G.labels P.last.succ
    rw [P.last_succ]; exact he.1
  · change e ≠ P.l P.last.succ
    rw [P.last_succ]
    intro h
    have e0 := he.2
    rw [h,lc] at e0
    simp [leftHead,show 0 < k by omega] at e0
  · change e ≠ P.c P.last.succ
    rw [P.last_succ]
    intro h
    have e0 := he.2
    rw [h,right] at e0
    contradiction
  · change (removeFirst k).outside (P.G.head P.last.succ (P.c P.last.succ)) =
      (removeFirst k).outside (P.G.head P.last.succ e)
    rw [P.last_succ,right,he.2]
    exact (removeFirst k).outside_lo 0

/-- A type F row with its horizontal clique omitted. -/
theorem punctured (h : H k) {e : Nat} (bad : P.TypeF e) :
    Hamilton (fun x => P.G.Valid x ∧ ¬ P.K e x) Flip P.l P.E := by
  obtain ⟨m,l,r,q⟩ := P.terminal_copy bad.terminal
  have path : Hamilton (fun z => P.B.Valid z ∧ z ≠ P.rayTail e) Flip P.L P.R := by
    rw [P.rayTail_eq]
    exact P.base.omit_alt h m l r q
  rw [← P.left_eq,← P.break_eq]
  apply path.map (addFirst P.a) (fun _ _ _ _ eq => (addFirst_inj eq).2)
    (fun _ _ _ _ f => rest_flip _ f)
  intro x
  constructor
  · rintro ⟨hx,notK⟩
    have a : x 0 = P.a := Classical.byContradiction (fun ne =>
      notK (P.outside_clique bad hx ne))
    have lift : addFirst P.a (x ∘ Fin.succ) = x := by rw [← a,addFirst_eta]
    refine ⟨_,⟨(first_valid _ P.exit_a _).mp (by rw [lift]; exact hx),?_⟩,lift⟩
    intro eq
    apply notK
    rw [← lift,P.K_first,lift]
    exact ⟨hx,eq⟩
  · rintro ⟨y,⟨hy,neq⟩,rfl⟩
    exact ⟨(first_valid _ P.exit_a _).mpr hy,fun h => neq ((P.K_first _ _ _).mp h).2⟩

end Ring
end Pivot
