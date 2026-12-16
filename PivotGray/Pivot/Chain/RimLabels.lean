module
public import Pivot.Chain.RimPrint

/-!
# Membership of the two projected layers

This module gathers the comparisons that do not require following a
redirected head. In particular no assumption on the number of stable
or changing crossings at either end is needed.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
  {f : Fin (n+2)} {z : State n} {a b : Nat} {x : State (n+2)}

theorem leftConstant (y : State m) :
    (P.net P.X).head 0 (P.L 0) = (P.net y).head 0 (P.L 0) :=
  (P.intL P.X 0).2.trans (P.intL y 0).2.symm

theorem rightConstant (y : State m) :
    (P.net P.X).head 0 (P.R 0) = (P.net y).head 0 (P.R 0) :=
  (P.intR P.X 0).2.trans (P.intR y 0).2.symm

theorem noChangeExit (y : State m) : ¬ P.NewChoice y P.e :=
  fun ch => ch.2 ((P.intE P.X).2.trans (P.intE y).2.symm)

theorem mobileOf (mem : a ∈ P.G.labels P.root)
    (ne : (P.net P.X).head 0 a ≠ (P.net y).head 0 a) : P.mobile y a := by
  refine ⟨⟨mem,fun h => ne ?_⟩,?_,?_,ne⟩
  · exact (P.headInside (i:=0) (j:=0) h).trans (P.headInside (i:=0) (j:=0) h).symm
  · rintro rfl; exact ne (P.leftConstant y)
  · rintro rfl; exact ne (P.rightConstant y)

theorem stableWords (bare : ¬ P.InternalCross)
    (front : (P.net P.X).head 0 a = (P.net y).head 0 a)
    (rear : ¬ P.NewChoice y b) :
    (P.net P.X).Valid (P.words z a b) ↔ (P.net y).Valid (P.words z a b) := by
  have eq : (∀ i, P.words z a b i ∈ (P.net P.X).labels i) →
      (P.net P.X).parent (P.words z a b) = (P.net y).parent (P.words z a b) := by
    intro mem
    funext i
    unfold Net.parent
    by_cases first : i = 0
    · subst i
      rw [P.wordsFirst]
      exact front
    by_cases last : i = Fin.last (n+1)
    · subst i
      have mb := mem (Fin.last (n+1))
      rw [P.wordsLast] at mb ⊢
      exact Classical.byContradiction fun ne => rear ⟨mb,ne⟩
    have hv : (Fin.last (n+1)).val = n+1 := rfl
    have hz : (0 : Fin (n+2)).val = 0 := rfl
    obtain ⟨j,rfl⟩ := P.isMiddle (j:=i) (by omega) (by omega)
    exact P.middleUnchanged bare j (mem _) _
  constructor
  · intro u; exact ⟨u.1,by rw [← eq u.1];exact u.2⟩
  · intro u; exact ⟨u.1,by rw [eq u.1];exact u.2⟩

theorem bareWords (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (ha : P.eligible a) :
    (P.net P.X).Valid (P.words z a P.e) ↔
      P.mids.Valid z ∧ (a = P.R 0 → z = P.innerR) :=
  (and_iff_left (P.pack_last z a)).symm.trans (P.packBare c bare ha)

theorem fixSlice (x : State (n+2)) : P.slice (P.force x) = P.slice x := by
  rw [← P.pack_eta]
  exact P.wordsSlice _ _ _

theorem allSlice (c : P.Crossing w y f)
    (hx : (P.net P.X).Valid x ∨ (P.net y).Valid x) : P.mids.Valid (P.slice x) := by
  rcases hx with hx|hx
  · by_cases e : x (Fin.last (n+1)) = P.e
    · exact P.validSlice ⟨hx,e⟩
    · rw [← P.fixSlice x]
      exact P.validSlice (P.forceDown ⟨hx,e⟩)
  · by_cases e : x (Fin.last (n+1)) = P.e
    · exact P.validSlice (P.subDown c ⟨hx,e⟩)
    · rw [← P.fixSlice x]
      exact P.validSlice (P.subDown c (P.forceDown ⟨hx,e⟩))

theorem classifyWords (c : P.Crossing w y f)
    (hx : (P.net P.X).Valid x ∨ (P.net y).Valid x) :
    ∃ g, P.stamp y g (x 0) (x (Fin.last (n+1))) := by
  by_cases rear : x (Fin.last (n+1)) = P.e
  · have ha : P.eligible (x 0) := by
      rcases hx with h|h
      · exact P.eligibleOf h
      · exact P.eligibleOf (P.subDown c ⟨h,rear⟩).1
    by_cases l : x 0 = P.L 0
    · exact ⟨.center,l,rear⟩
    by_cases r : x 0 = P.R 0
    · exact ⟨.step,r,rear⟩
    by_cases e : (P.net P.X).head 0 (x 0) = (P.net y).head 0 (x 0)
    · exact ⟨.fixed,⟨ha,l,r,e⟩,rear⟩
    · exact ⟨.move,⟨ha,l,r,e⟩,rear⟩
  · have low : x 0 = P.L 0 := hx.elim
      (fun h => P.upFirst c P.validX ⟨h,rear⟩)
      (fun h => P.upFirst c c.valid ⟨h,rear⟩)
    by_cases e : P.NewChoice y (x (Fin.last (n+1)))
    · exact ⟨.delta,low,e,rear⟩
    · exact ⟨.back _,low,rfl,rear,hx.elim (fun h => h.1 _) (fun h => h.1 _),e⟩

/-- Backward labels are indexed by their literal value. This list is
common to both projections. -/
noncomputable def backwards (z : State n) : List Nat :=
  Classical.choose (nodupSelect (P.G.labels P.knot)
    (fun b => b ≠ P.e ∧ (P.net P.X).Valid (P.words z (P.L 0) b)))

theorem memBackwards :
    b ∈ P.backwards z ↔ b ≠ P.e ∧ (P.net P.X).Valid (P.words z (P.L 0) b) := by
  have e := (Classical.choose_spec (nodupSelect (P.G.labels P.knot)
    (fun b => b ≠ P.e ∧ (P.net P.X).Valid (P.words z (P.L 0) b)))).2 b
  apply e.trans
  exact and_iff_right_of_imp (by
    intro h
    have hb := h.2.1 (Fin.last (n+1))
    rw [P.wordsLast] at hb
    exact hb)

theorem leftBackwards : P.L (Fin.last (n+1)) ∈ P.backwards P.innerL := by
  apply P.memBackwards.mpr
  refine ⟨P.Lne,?_⟩
  change (P.net P.X).Valid (P.words (P.slice P.L) (P.L 0) _)
  rw [P.wordsEta]
  exact (P.upLeft P.X).1

theorem backStamp (c : P.Crossing w y f) (h : b ∈ P.backwards z) :
    P.stamp y (.back b) (P.L 0) b := by
  obtain ⟨ne,hv⟩ := P.memBackwards.mp h
  have hb := hv.1 (Fin.last (n+1))
  have ns := P.noLoop c hv
  rw [P.wordsLast] at hb ns
  exact ⟨rfl,rfl,ne,hb,ns⟩

theorem firstPrint (c : P.Crossing w y f) :
    P.prints y (Rim.W P.innerL (P.L (Fin.last (n+1))) false) (P.L,false) :=
  ⟨_,_,P.backStamp c P.leftBackwards,Prod.ext (P.wordsEta P.L) rfl⟩

theorem lastPrint (y : State m) :
    P.prints y (Rim.B1 P.innerR) (P.R,true) :=
  ⟨P.R 0,P.e,⟨rfl,rfl⟩,Prod.ext P.pack_right rfl⟩

theorem lastAlone (y : State m) (t : State (n+2) × Bool)
    (ht : P.prints y (Rim.B1 P.innerR) t) : t = (P.R,true) := by
  obtain ⟨a,b,hs,rfl⟩ := ht
  change a = P.R 0 ∧ b = P.e at hs
  obtain ⟨rfl,rfl⟩ := hs
  exact Prod.ext P.pack_right rfl

theorem printable {T : State n → Prop} {D J : Bool}
    (c : P.Crossing w y f) (mov : ∃ a, P.mobile y a)
    (dh : D = true ↔ ∃ a, P.NewChoice y a) (jh : J = true ↔ ∃ a, P.unmoved y a)
    (v : Rim.V (State n)) (hv : Rim.Palette P.mids.Valid T P.innerR P.backwards D J v) :
    ∃ a b, P.stamp y v.2.1 a b := by
  rcases v with ⟨z,g,t⟩
  cases g with
  | center => exact ⟨P.L 0,P.e,rfl,rfl⟩
  | step => exact ⟨P.R 0,P.e,rfl,rfl⟩
  | move =>
    obtain ⟨a,ha⟩ := mov
    exact ⟨a,P.e,ha,rfl⟩
  | fixed =>
    obtain ⟨a,ha⟩ := jh.mp hv.2
    exact ⟨a,P.e,ha,rfl⟩
  | delta =>
    have e : D = true ∧ t = true ∧ T z := hv.2
    obtain ⟨b,hb⟩ := dh.mp e.1
    exact ⟨P.L 0,b,rfl,hb,fun e => P.noChangeExit y (e ▸ hb)⟩
  | back i => exact ⟨_,_,P.backStamp (z:=z) (b:=i) c hv.2⟩

end Pivot.ClockFrame
