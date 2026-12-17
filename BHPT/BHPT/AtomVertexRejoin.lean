module
public import BHPT.AtomPayment

@[expose] public section

namespace BHPT.AtomPrep

open Binary Nibble
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

theorem PaidOrdinaryAtoms.choice_exists (P : PaidOrdinaryAtoms S) (a : Fin j) :
    ∃ R : AtomRealization (S a),(Sigma.mk a R : AtomChoice S)∈P.choices := by
  obtain ⟨t,ht,who⟩ := List.mem_map.mp (P.allJobs.mem_iff.mpr (List.mem_finRange a))
  rcases t with ⟨b,R⟩
  change b=a at who
  subst b
  exact ⟨R,ht⟩

noncomputable def PaidOrdinaryAtoms.pick (P : PaidOrdinaryAtoms S) (a : Fin j) :
    AtomRealization (S a) :=
  Classical.choose (P.choice_exists a)

theorem PaidOrdinaryAtoms.pick_mem (P : PaidOrdinaryAtoms S) (a : Fin j) :
    (Sigma.mk a (P.pick a) : AtomChoice S)∈P.choices :=
  Classical.choose_spec (P.choice_exists a)

private theorem symmetric_pairwise_members {α : Type} {R : α→α→Prop}
    (sym : ∀ ⦃x y⦄,R x y→R y x)
    (L : List α) (pw : L.Pairwise R) {a b : α} (ha : a∈L) (hb : b∈L) (ne : a≠b) : R a b := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    have p := List.pairwise_cons.mp pw
    rcases List.mem_cons.mp ha with xA|aL
    · rcases List.mem_cons.mp hb with xB|bL
      · exact False.elim (ne (xA.trans xB.symm))
      · rw [xA]
        exact p.1 _ bL
    · rcases List.mem_cons.mp hb with xB|bL
      · rw [xB]
        exact sym (p.1 _ aL)
      · exact ih p.2 aL bL

theorem PaidOrdinaryAtoms.no_shared_slot (P : PaidOrdinaryAtoms S) {a b : Fin j}
    (ne : a≠b) {i : Fin g} {z : Fin v}
    (ha : (i,z)∈AtomChoice.slots (Sigma.mk a (P.pick a)))
    (hb : (i,z)∈AtomChoice.slots (Sigma.mk b (P.pick b))) : False := by
  have p := (List.pairwise_flatMap.mp P.slotsDistinct).2
  have x := symmetric_pairwise_members (R := fun t u : AtomChoice S =>
    ∀ x∈t.slots,∀ y∈u.slots,x≠y)
    (fun {_ _} f x hx y hy e => f y hy x hx e.symm)
    P.choices p (P.pick_mem a) (P.pick_mem b) (fun e => ne (congrArg Sigma.fst e))
  exact x _ ha _ hb rfl

theorem PaidOrdinaryAtoms.no_shared_edge (P : PaidOrdinaryAtoms S) {a b : Fin j}
    (ne : a≠b) {e : Edge v} (ha : e∈(P.pick a).edges) (hb : e∈(P.pick b).edges) : False := by
  have p := (List.pairwise_flatMap.mp P.edgesDistinct).2
  have x := symmetric_pairwise_members (R := fun t u : AtomChoice S =>
    ∀ x∈t.edges,∀ y∈u.edges,x≠y)
    (fun {_ _} f x hx y hy e => f y hy x hx e.symm)
    P.choices p (P.pick_mem a) (P.pick_mem b) (fun e => ne (congrArg Sigma.fst e))
  exact x _ ha _ hb rfl

inductive AtomVertexPhase (S : Fin j→AtomTemplate v g)
  | old
  | ordinary (a : Fin j) (x : Fin (S a).free)
  | terminal

def AtomVertexPhase.active : AtomVertexPhase S→Bool
  | .terminal => false
  | _ => true

theorem AtomVertexPhase.inactive {a : AtomVertexPhase S} : a.active=false ↔ a=.terminal := by
  cases a <;> simp [AtomVertexPhase.active]

/-- The original-tree side of the atom handoff. Statement fields
are precise partition and reservation checks: no unknown vertex
image, matching, or complete frame is smuggled in. -/
structure OrdinaryVertexLayout (F : Family g) (S : Fin j→AtomTemplate v g) where
  phase : (i : Fin g)→Fin (F i).order→AtomVertexPhase S
  before : (i : Fin g)→Fin (F i).order→Fin v
  oldInjective : ∀ i x y,phase i x=.old→phase i y=.old→before i x=before i y→x=y
  ordinaryGuest : ∀ i x a y,phase i x=.ordinary a y→(S a).guest=i
  ordinaryLabelsUnique : ∀ i x y a z,phase i x=.ordinary a z→phase i y=.ordinary a z→x=y
  oldProtected : ∀ i x a z,phase i x=.old→(S a).guest=i→(S a).slotOK z=true→before i x≠z
  parent : (i : Fin g)→Fin (F i).order→Fin (F i).order
  parentKeeps : ∀ i x,phase i x=.terminal→(phase i (parent i x)).active=true
  parentUnique : ∀ i x y,phase i x=.terminal→phase i y=.terminal→parent i x=parent i y→x=y

noncomputable def OrdinaryVertexLayout.placed {F : Family g}
    (L : OrdinaryVertexLayout F S) (P : PaidOrdinaryAtoms S)
    (i : Fin g) (x : Fin (F i).order) : Fin v :=
  match L.phase i x with
  | .ordinary a t => (P.pick a).embedding.toFun (Fin.castAdd (S a).fixed t)
  | _ => L.before i x

theorem OrdinaryVertexLayout.placed_ordinary {F : Family g} (L : OrdinaryVertexLayout F S)
    (P : PaidOrdinaryAtoms S) {i x a t} (h : L.phase i x=.ordinary a t) :
    L.placed P i x=(P.pick a).embedding.toFun (Fin.castAdd (S a).fixed t) := by
  simp only [OrdinaryVertexLayout.placed,h]

theorem OrdinaryVertexLayout.placed_old {F : Family g} (L : OrdinaryVertexLayout F S)
    (P : PaidOrdinaryAtoms S) {i x} (h : L.phase i x=.old) : L.placed P i x=L.before i x := by
  simp only [OrdinaryVertexLayout.placed,h]

private theorem pick_slot_membership (P : PaidOrdinaryAtoms S) (a : Fin j) (t : Fin (S a).free) :
    ((S a).guest,(P.pick a).embedding.toFun (Fin.castAdd (S a).fixed t))∈
      AtomChoice.slots (Sigma.mk a (P.pick a)) :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t,List.mem_finRange t,rfl⟩,rfl⟩

theorem OrdinaryVertexLayout.placed_injective {F : Family g} (L : OrdinaryVertexLayout F S)
    (P : PaidOrdinaryAtoms S) (i : Fin g) {x y : Fin (F i).order}
    (X : (L.phase i x).active=true) (Y : (L.phase i y).active=true)
    (eq : L.placed P i x=L.placed P i y) : x=y := by
  cases hx : L.phase i x with
  | terminal => simp [hx,AtomVertexPhase.active] at X
  | old =>
    cases hy : L.phase i y with
    | terminal => simp [hy,AtomVertexPhase.active] at Y
    | old =>
      rw [L.placed_old P hx,L.placed_old P hy] at eq
      exact L.oldInjective i x y hx hy eq
    | ordinary b s =>
      rw [L.placed_old P hx,L.placed_ordinary P hy] at eq
      exact False.elim ((L.oldProtected i x b _ hx (L.ordinaryGuest _ _ _ _ hy) ((P.pick b).slotsAllowed s)) eq)
  | ordinary a t =>
    cases hy : L.phase i y with
    | terminal => simp [hy,AtomVertexPhase.active] at Y
    | old =>
      rw [L.placed_ordinary P hx,L.placed_old P hy] at eq
      exact False.elim ((L.oldProtected i y a _ hy (L.ordinaryGuest _ _ _ _ hx)
        ((P.pick a).slotsAllowed t)) eq.symm)
    | ordinary b s =>
      rw [L.placed_ordinary P hx,L.placed_ordinary P hy] at eq
      by_cases ne : a=b
      · subst b
        have d : t=s := Fin.ext
          (congrArg (fun k : Fin ((S a).free+(S a).fixed) => k.val) ((P.pick a).embedding.injective eq))
        subst s
        exact L.ordinaryLabelsUnique i x y a t hx hy
      · have ha := pick_slot_membership P a t
        have hb := pick_slot_membership P b s
        have ga := L.ordinaryGuest _ _ _ _ hx
        have gb := L.ordinaryGuest _ _ _ _ hy
        rw [ga] at ha
        rw [gb,←eq] at hb
        exact False.elim (P.no_shared_slot ne ha hb)

noncomputable def OrdinaryVertexLayout.frame {F : Family g} (L : OrdinaryVertexLayout F S)
    (P : PaidOrdinaryAtoms S) : Leaf.Frames F v := fun i => ⟨
  fun x => (L.phase i x).active,L.placed P i,L.parent i,
  fun {_ _} hx hy eq => L.placed_injective P i hx hy eq,
  fun x hx => L.parentKeeps i x (AtomVertexPhase.inactive.mp hx),
  fun {_ _} hx hy e => L.parentUnique i _ _ (AtomVertexPhase.inactive.mp hx) (AtomVertexPhase.inactive.mp hy) e
  ⟩

end BHPT.AtomPrep
