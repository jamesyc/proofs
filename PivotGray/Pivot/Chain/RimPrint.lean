module
public import Pivot.Chain.RimPath
public import Pivot.Local.ChangedEnd

/-!
# Restoring all copies of each endpoint label

Every abstract group has a fibre of pairs (first label, last label).
One coordinate is constant throughout each fibre.  The matching with
an adjacent interior state or the opposite layer uses the exact same
pair; a change of group can use any pair in the destination fibre.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {y : State m}
  {g h : Rim.Group} {a b i j : Nat} {z z' : State n}

def words (_P : ClockFrame (n+1) m) (z : State n) (a b : Nat) : State (n+2) :=
  addLast (addFirst a z) b

theorem wordsFirst (z : State n) (a b : Nat) : P.words z a b 0 = a :=
  (addLast_low (addFirst a z) b 0).trans (addFirst_zero _ _)

theorem wordsLast (z : State n) (a b : Nat) : P.words z a b (Fin.last (n+1)) = b :=
  addLast_high _ _

theorem wordsSlice (z : State n) (a b : Nat) : P.slice (P.words z a b) = z :=
  funext fun i => (addLast_low (addFirst a z) b i.succ).trans (addFirst_succ _ _ _)

theorem wordsEta (x : State (n+2)) :
    P.words (P.slice x) (x 0) (x (Fin.last (n+1))) = x := by
  have eq : addFirst (x 0) (P.slice x) = x ∘ Fin.castAdd 1 := addFirst_eta (x ∘ Fin.castAdd 1)
  rw [words,eq,addLast_eta]

theorem wordsInj (e : P.words z a b = P.words z' i j) :
    z = z' ∧ a = i ∧ b = j := by
  obtain ⟨u,v⟩ := addLast_inj e
  obtain ⟨p,q⟩ := addFirst_inj u
  exact ⟨q,p,v⟩

theorem wordsMiddle (e : Flip z z') (a b : Nat) :
    Flip (P.words z a b) (P.words z' a b) :=
  addLast_flip (.inl ⟨rest_flip _ e,rfl⟩)

theorem wordsFront (z : State n) (ne : a ≠ i) (b : Nat) :
    Flip (P.words z a b) (P.words z i b) :=
  addLast_flip (.inl ⟨first_flip _ ne,rfl⟩)

theorem wordsRear (z : State n) (a : Nat) (ne : b ≠ j) :
    Flip (P.words z a b) (P.words z a j) :=
  addLast_flip (.inr ⟨rfl,ne⟩)

def mobile (y : State m) (a : Nat) :=
  P.eligible a ∧ a ≠ P.L 0 ∧ a ≠ P.R 0 ∧ (P.net P.X).head 0 a ≠ (P.net y).head 0 a
def unmoved (y : State m) (a : Nat) :=
  P.eligible a ∧ a ≠ P.L 0 ∧ a ≠ P.R 0 ∧ (P.net P.X).head 0 a = (P.net y).head 0 a

def stamp (y : State m) : Rim.Group → Nat → Nat → Prop
  | .center,a,b => a = P.L 0 ∧ b = P.e
  | .step,a,b => a = P.R 0 ∧ b = P.e
  | .fixed,a,b => P.unmoved y a ∧ b = P.e
  | .move,a,b => P.mobile y a ∧ b = P.e
  | .delta,a,b => a = P.L 0 ∧ P.NewChoice y b ∧ b ≠ P.e
  | .back d,a,b => a = P.L 0 ∧ b = d ∧ b ≠ P.e ∧ b ∈ P.G.labels P.knot ∧ ¬ P.NewChoice y b

def prints (y : State m) (v : Rim.V (State n)) (x : State (n+2) × Bool) :=
  ∃ a b, P.stamp y v.2.1 a b ∧ (P.words v.1 a b,v.2.2) = x

theorem stampUnique (hg : P.stamp y g a b) (hh : P.stamp y h a b) : g = h := by
  have nr := P.LR0
  cases g <;> cases h <;> simp only [stamp,mobile,unmoved] at hg hh <;> grind

theorem stampFront (hg : P.stamp y g a b) (fg : g.front) :
    b = P.e ∧ a ∈ P.G.labels P.root := by
  have ml : P.L 0 ∈ P.G.labels P.root := P.eligibleLeft.1
  have mr : P.R 0 ∈ P.G.labels P.root := P.eligibleRight.1
  cases g <;> simp only [stamp,mobile,unmoved,eligible] at hg <;>
    simp only [Rim.Group.front] at fg <;> grind

theorem stampRear (hg : P.stamp y g a b) (fg : g.rear) :
    a = P.L 0 ∧ b ∈ P.G.labels P.knot := by
  have me : P.e ∈ P.G.labels P.knot := (P.intE P.X).1
  cases g <;> simp only [stamp,NewChoice] at hg <;>
    simp only [Rim.Group.rear] at fg <;> grind

theorem printsUnique {v u : Rim.V (State n)} {x : State (n+2) × Bool}
    (hv : P.prints y v x) (hu : P.prints y u x) : v = u := by
  obtain ⟨a,b,hs,rfl⟩ := hv
  obtain ⟨i,j,ht,eq⟩ := hu
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  obtain ⟨q,rfl,rfl⟩ := P.wordsInj e
  exact Prod.ext q.symm (Prod.ext (P.stampUnique hs ht) f.symm)

theorem printClan (v : Rim.V (State n)) (x : State (n+2) × Bool)
    (hx : P.prints y v x) : ∃ t, P.prints y v t ∧
    Hamilton (P.prints y v) (StripAdj Flip) x t := by
  obtain ⟨a,b,hs,rfl⟩ := hx
  by_cases fg : v.2.1.front = true
  · obtain ⟨_,ha⟩ := P.stampFront hs fg
    obtain ⟨T,_,em⟩ := nodupSelect (P.G.labels P.root) (fun i => P.stamp y v.2.1 i b)
    obtain ⟨i,hi,q⟩ := cliqueFrom T ((em _).mpr ⟨ha,hs⟩)
    refine ⟨_,⟨i,b,((em _).mp hi).2,rfl⟩,?_⟩
    apply q.map (fun i => (P.words v.1 i b,v.2.2))
      (fun _ _ _ _ e => (P.wordsInj (Prod.mk.inj e).1).2.1)
      (fun _ _ _ _ ne => .inl ⟨P.wordsFront _ ne _,rfl⟩)
    intro x
    constructor
    · rintro ⟨j,k,hj,rfl⟩
      obtain ⟨ek,mj⟩ := P.stampFront hj fg
      have e := ek.trans (P.stampFront hs fg).1.symm
      clear ek; subst k
      exact ⟨j,(em _).mpr ⟨mj,hj⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j,b,((em _).mp hj).2,rfl⟩
  · have rg : v.2.1.rear := by
      cases e : v.2.1 <;> simp [e,Rim.Group.front,Rim.Group.rear] at fg ⊢
    obtain ⟨_,hb⟩ := P.stampRear hs rg
    obtain ⟨T,_,em⟩ := nodupSelect (P.G.labels P.knot) (fun i => P.stamp y v.2.1 a i)
    obtain ⟨i,hi,q⟩ := cliqueFrom T ((em _).mpr ⟨hb,hs⟩)
    refine ⟨_,⟨a,i,((em _).mp hi).2,rfl⟩,?_⟩
    apply q.map (fun i => (P.words v.1 a i,v.2.2))
      (fun _ _ _ _ e => (P.wordsInj (Prod.mk.inj e).1).2.2)
      (fun _ _ _ _ ne => .inl ⟨P.wordsRear _ _ ne,rfl⟩)
    intro x
    constructor
    · rintro ⟨j,k,hk,rfl⟩
      obtain ⟨ej,mk⟩ := P.stampRear hk rg
      have e := ej.trans (P.stampRear hs rg).1.symm
      clear ej; subst j
      exact ⟨k,(em _).mpr ⟨mk,hk⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨a,j,((em _).mp hj).2,rfl⟩

theorem printExpansion (U : Rim.V (State n) → Prop)
    (live : ∀ v, U v → ∃ a b, P.stamp y v.2.1 a b) :
    Fibre.Expansion U (Rim.Next Flip) (P.prints y) (StripAdj Flip) := by
  refine ⟨fun _ _ _ _ _ => P.printsUnique,fun v _ => P.printClan v,?_⟩
  rintro ⟨z,g,c⟩ _ ⟨u,h,t⟩ hu edge _ ⟨a,b,hg,rfl⟩
  change P.stamp y g a b at hg
  rcases edge with ⟨s,e⟩|⟨e,d,n⟩|⟨e,d,n,f⟩
  · change (g,c) = (h,t) at e
    cases e
    exact ⟨_,⟨a,b,hg,rfl⟩,.inl ⟨P.wordsMiddle s _ _,rfl⟩⟩
  · change z = u at e
    change g = h at d
    subst u h
    exact ⟨_,⟨a,b,hg,rfl⟩,.inr ⟨rfl,n⟩⟩
  · change z = u at e
    change c = t at d
    subst u t
    obtain ⟨i,j,hh⟩ := live _ hu
    change P.stamp y h i j at hh
    refine ⟨_,⟨i,j,hh,rfl⟩,.inl ⟨?_,rfl⟩⟩
    rcases f with ⟨fg,fh⟩|⟨rg,rh⟩
    · have ej := (P.stampFront hg fg).1.trans (P.stampFront hh fh).1.symm
      subst j
      apply P.wordsFront
      intro eq
      subst i
      exact n (P.stampUnique hg hh)
    · have ei := (P.stampRear hg rg).1.trans (P.stampRear hh rh).1.symm
      subst i
      apply P.wordsRear
      intro eq
      subst j
      exact n (P.stampUnique hg hh)

end Pivot.ClockFrame
