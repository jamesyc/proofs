module
public import Pivot.Local.Bookend

/-!
# Rows with crossings only at the ends

We first handle the two-layer problem independently of the interior
line.  A group is a type of *label*, not an individual copy.  Equal
groups in adjacent rows or in opposite layers can be joined using the
same copy.  Different front groups and different rear groups can be
joined within a layer, with the centre belonging to both cliques.

In §10.2, A and A′ are `Rim.A` and `Rim.P`: the same changed first
label in the two layers. The latter name is local to this notation,
not the letter P in the triangle strip of §9.
-/
@[expose] public section
namespace Pivot.Rim

inductive Group
  | center | move | fixed | step | delta | back (d : Nat)
  deriving DecidableEq

def Group.front : Group → Bool
  | .center | .move | .fixed | .step => true
  | _ => false

def Group.rear : Group → Bool
  | .center | .back _ | .delta => true
  | _ => false

abbrev V (α : Type) := α × Group × Bool

variable {α : Type} {R : α → α → Prop}

abbrev X (z : α) : V α := (z,.center,false)
abbrev Y (z : α) : V α := (z,.center,true)
abbrev A (z : α) : V α := (z,.move,false)
abbrev P (z : α) : V α := (z,.move,true)
abbrev B0 (z : α) : V α := (z,.step,false)
abbrev B1 (z : α) : V α := (z,.step,true)
abbrev F (z : α) : V α := (z,.delta,true)
abbrev W (z : α) (d : Nat) (b : Bool) : V α := (z,.back d,b)
abbrev K (z : α) (b : Bool) : V α := (z,.fixed,b)

def Next (R : α → α → Prop) (x y : V α) : Prop :=
  (R x.1 y.1 ∧ x.2 = y.2) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2) ∨
  (x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ x.2.1 ≠ y.2.1 ∧
    ((x.2.1.front ∧ y.2.1.front) ∨ (x.2.1.rear ∧ y.2.1.rear)))

theorem sym (s : ∀ {i j}, R i j → R j i) : ∀ {x y}, Next R x y → Next R y x := by
  intro x y h
  rcases h with ⟨e,f⟩ | ⟨e,f,g⟩ | ⟨e,f,g,t⟩
  · exact .inl ⟨s e,f.symm⟩
  · exact .inr (.inl ⟨e.symm,f.symm,Ne.symm g⟩)
  · exact .inr (.inr ⟨e.symm,f.symm,Ne.symm g,t.imp And.symm And.symm⟩)

theorem slide {i j : α} {g : Group} {b : Bool} (h : R i j) :
    Next R (i,g,b) (j,g,b) := .inl ⟨h,rfl⟩

theorem rung {z : α} {g : Group} {b c : Bool} (h : b ≠ c) :
    Next R (z,g,b) (z,g,c) := .inr (.inl ⟨rfl,rfl,h⟩)

theorem front {z : α} {g h : Group} {b : Bool} (ng : g ≠ h)
    (fg : g.front) (fh : h.front) : Next R (z,g,b) (z,h,b) :=
  .inr (.inr ⟨rfl,rfl,ng,.inl ⟨fg,fh⟩⟩)

theorem rear {z : α} {g h : Group} {b : Bool} (ng : g ≠ h)
    (fg : g.rear) (fh : h.rear) : Next R (z,g,b) (z,h,b) :=
  .inr (.inr ⟨rfl,rfl,ng,.inr ⟨fg,fh⟩⟩)

/-- A single row may have an arbitrary collection of live backward
choices. The matching between the two cliques uses identical labels. -/
def Back (B : α → List Nat) (z : α) (v : V α) : Prop :=
  v.1 = z ∧ ∃ d ∈ B z, v.2.1 = .back d

def Core (B : α → List Nat) (z : α) (v : V α) : Prop :=
  v = X z ∨ v = Y z ∨ Back B z v

def Red (B : α → List Nat) (D : Bool) (z : α) (v : V α) : Prop :=
  Core B z v ∨ v = A z ∨ (D ∧ v = F z)

def Blue (B : α → List Nat) (z : α) (v : V α) : Prop :=
  Core B z v ∨ v = A z ∨ v = P z

def Done (r : α) (v : V α) : Prop := v = B0 r ∨ v = B1 r

def Area (S : α → Prop) (C : α → V α → Prop) (v : V α) : Prop :=
  S v.1 ∧ C v.1 v

def Keep (S : α → Prop) (v : V α) : Prop := S v.1 ∧ v.2.1 = .fixed

variable (B : α → List Nat) {z : α} {d : Nat}

theorem backPath (R : α → α → Prop) (hd : d ∈ B z) :
    Hamilton (Back B z) (Next R) (W z d false) (W z d true) := by
  obtain ⟨u,_,h⟩ := cliqueFrom (B z) hd
  have q := h.perimeter (fun e => Ne.symm e) false
  apply q.map (fun t => W z t.1 t.2)
  · rintro ⟨i,b⟩ _ ⟨j,c⟩ _
    simp [W]
  · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ (⟨n,e⟩ | ⟨e,n⟩)
    · change b = c at e
      subst c
      exact rear (fun h => n (Group.back.inj h)) rfl rfl
    · change i = j at e
      subst j
      exact rung n
  · rintro ⟨w,g,b⟩
    constructor
    · rintro ⟨h, i,hi,e⟩
      exact ⟨(i,b),hi,Prod.ext h.symm (Prod.ext e.symm rfl)⟩
    · rintro ⟨⟨i,c⟩,hi,e⟩
      cases e
      exact ⟨rfl,i,hi,rfl⟩

theorem corePath (R : α → α → Prop) (z : α) :
    Hamilton (Core B z) (Next R) (X z) (Y z) := by
  have x := Hamilton.singleton (X z) (Next R)
  have y := Hamilton.singleton (Y z) (Next R)
  by_cases h : ∃ d, d ∈ B z
  · obtain ⟨d,hd⟩ := h
    have q := x.join (backPath B R hd)
      (by rintro _ rfl ⟨_,i,_,e⟩; cases e) (rear (by nofun) rfl rfl)
    apply (q.join y (by
      intro v f a
      subst v
      rcases f with e | ⟨_,i,_,e⟩ <;> cases e) (rear (by nofun) rfl rfl)).congr
    intro v
    unfold Core
    grind
  · apply (x.join y (by rintro _ rfl e; cases e) (rung (by decide))).congr
    intro v
    unfold Core Back
    grind

theorem donePath (R : α → α → Prop) (r : α) :
    Hamilton (Done r) (Next R) (B0 r) (B1 r) :=
  (Hamilton.singleton (B0 r) _).join (Hamilton.singleton (B1 r) _)
    (by rintro _ rfl e; cases e) (rung (by decide))

theorem keepPath {S : α → Prop} {u v : α} (h : Hamilton S R u v)
    (s : ∀ {i j}, R i j → R j i) (b : Bool) :
    Hamilton (Keep S) (Next R) (K u b) (K u (!b)) := by
  apply (h.perimeter s b).map (fun t => K t.1 t.2)
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _
    simp [K]
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ (⟨n,e⟩ | ⟨e,n⟩)
    · change x = y at e
      subst y; exact slide n
    · change i = j at e
      subst j; exact rung n
  · rintro ⟨w,g,x⟩
    constructor
    · rintro ⟨h,e⟩
      exact ⟨(w,x),h,Prod.ext rfl (Prod.ext e.symm rfl)⟩
    · rintro ⟨⟨i,c⟩,hi,e⟩
      cases e
      exact ⟨hi,rfl⟩

theorem redRow (D : Bool) {v : V α} (h : Red B D z v) : v.1 = z := by
  unfold Red Core Back at h
  grind

theorem blueRow {v : V α} (h : Blue B z v) : v.1 = z := by
  unfold Blue Core Back at h
  grind

theorem redArea (D : Bool) (z : α) (S : α → Prop) (v : V α) :
    Red B D z v ∨ Area S (Red B D) v ↔ Area (fun x => x = z ∨ S x) (Red B D) v := by
  unfold Area
  by_cases e : v.1 = z
  · subst z; simp
  grind [redRow]

theorem blueArea (z : α) (S : α → Prop) (v : V α) :
    Blue B z v ∨ Area S (Blue B) v ↔ Area (fun x => x = z ∨ S x) (Blue B) v := by
  unfold Area
  by_cases e : v.1 = z
  · subst z; simp
  grind [blueRow]

end Pivot.Rim
