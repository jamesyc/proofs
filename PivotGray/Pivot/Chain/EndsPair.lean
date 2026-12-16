module
public import Pivot.Chain.RimLabels
public import Pivot.Chain.ChangedHeads

/-!
# The first two layers when a first crossing changes its head

The red and blue interior rows use different pairs of active labels.
The match with the original, labelled assignments is exact, including
when the interior interval is empty. After traversing the abstract
palette, the fibre expansion restores every literal copy.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
  {f : Fin (n+2)} {z : State n} {a b : Nat} {D J : Bool}

theorem headPartition (h : ∀ j, j ≤ n → H j) (c : P.Crossing w y f) :
    Rim.SplitRows P.mids.Valid (P.RedHead f) Flip P.innerL P.innerR := by
  rcases P.threeParts f with rfl | rfl | ⟨i,rfl⟩
  · exact .inl (fun x _ => P.redFirst x)
  · have e := c.below
    simp at e
  · obtain ⟨v,t,u,g,s,e,q⟩ := P.partitions h i
    have red : ∀ x, P.Tone i x ↔ P.mids.Valid x ∧ P.RedHead (P.middle i) x :=
      fun x => and_congr_right fun _ => (P.redMiddle x i).symm
    have blue : ∀ x, P.Vone i x ↔ P.mids.Valid x ∧ ¬ P.RedHead (P.middle i) x := by
      intro x
      rw [P.redMiddle,Vone]
      simp
    exact .inr ⟨v,t,u,g.congr red,s,(blue t).mp e,q.congr blue⟩

theorem noBackwards (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (ne : P.innerL ≠ P.innerR) : P.backwards P.innerR = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨nb,hx⟩ := P.memBackwards.mp hb
  exact P.noBackRight c bare ne nb hx

theorem stampActive (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (dh : D = true ↔ ∃ a, P.NewChoice y a) (jh : J = true ↔ ∃ a, P.unmoved y a)
    (hz : P.mids.Valid z) (g : Rim.Group) (t : Bool) (hs : P.stamp y g a b) :
    Rim.Palette P.mids.Valid (P.RedHead f) P.innerR P.backwards D J (z,g,t) ↔
      Double (P.net P.X).Valid (P.net y).Valid (P.words z a b,t) := by
  cases g with
  | center =>
    change a = P.L 0 ∧ b = P.e at hs
    obtain ⟨rfl,rfl⟩ := hs
    have hx := (P.bareWords c bare P.eligibleLeft).mpr ⟨hz,fun e => (P.LR0 e).elim⟩
    have hy := (P.stableWords bare (P.leftConstant y) (P.noChangeExit y)).mp hx
    cases t <;> simp [Rim.Palette,Double,hz,hx,hy]
  | step =>
    change a = P.R 0 ∧ b = P.e at hs
    obtain ⟨rfl,rfl⟩ := hs
    have hx : (P.net P.X).Valid (P.words z (P.R 0) P.e) ↔ z = P.innerR := by
      rw [P.bareWords c bare P.eligibleRight]
      simp [hz]
    have hy := (P.stableWords bare (P.rightConstant y) (P.noChangeExit y)).symm.trans hx
    cases t <;> simp [Rim.Palette,Double,hz,hx,hy]
  | fixed =>
    change P.unmoved y a ∧ b = P.e at hs
    obtain ⟨ha,rfl⟩ := hs
    have j := jh.mpr ⟨a,ha⟩
    have hx := (P.bareWords c bare ha.1).mpr ⟨hz,fun e => (ha.2.2.1 e).elim⟩
    have hy := (P.stableWords bare ha.2.2.2 (P.noChangeExit y)).mp hx
    cases t <;> simp [Rim.Palette,Double,hz,hx,hy,j]
  | move =>
    change P.mobile y a ∧ b = P.e at hs
    obtain ⟨ha,rfl⟩ := hs
    have hx := (P.bareWords c bare ha.1).mpr ⟨hz,fun e => (ha.2.2.1 e).elim⟩
    have hy : (P.net y).Valid (P.words z a P.e) ↔ ¬ P.RedHead f z :=
      P.changedFirst c bare hz ha.1.1 ha.2.2.2
    cases t <;> simp [Rim.Palette,Double,hz,hx,hy]
  | delta =>
    change a = P.L 0 ∧ P.NewChoice y b ∧ b ≠ P.e at hs
    obtain ⟨rfl,hb,_⟩ := hs
    have d := dh.mpr ⟨b,hb⟩
    have hx : ¬ (P.net P.X).Valid (P.words z (P.L 0) b) := by
      intro hv
      have e := P.noLoop c hv
      rw [P.wordsLast] at e
      exact e hb
    have hy : (P.net y).Valid (P.words z (P.L 0) b) ↔ P.RedHead f z :=
      P.changedLast c bare hz hb
    cases t <;> simp [Rim.Palette,Double,hz,hx,hy,d]
  | back i =>
    change a = P.L 0 ∧ b = i ∧ b ≠ P.e ∧ b ∈ P.G.labels P.knot ∧ ¬ P.NewChoice y b at hs
    obtain ⟨rfl,rfl,nb,_,ns⟩ := hs
    have e : b ∈ P.backwards z ↔ (P.net P.X).Valid (P.words z (P.L 0) b) :=
      P.memBackwards.trans (and_iff_right nb)
    have q := e.trans (P.stableWords bare (P.leftConstant y) ns)
    cases t
    · exact (and_iff_right hz).trans e
    · exact (and_iff_right hz).trans q

theorem stampsCover (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (dh : D = true ↔ ∃ a, P.NewChoice y a) (jh : J = true ↔ ∃ a, P.unmoved y a)
    (v : State (n+2) × Bool) :
    (∃ t, Rim.Palette P.mids.Valid (P.RedHead f) P.innerR P.backwards D J t ∧
      P.prints y t v) ↔ Double (P.net P.X).Valid (P.net y).Valid v := by
  constructor
  · rintro ⟨⟨z,g,t⟩,hv,a,b,hs,rfl⟩
    exact (P.stampActive c bare dh jh hv.1 g t hs).mp hv
  · rcases v with ⟨x,t⟩
    intro hv
    have u : (P.net P.X).Valid x ∨ (P.net y).Valid x := by
      cases t
      · exact .inl hv
      · exact .inr hv
    obtain ⟨g,hg⟩ := P.classifyWords c u
    refine ⟨(P.slice x,g,t),?_,_,_,hg,Prod.ext (P.wordsEta x) rfl⟩
    apply (P.stampActive c bare dh jh (P.allSlice c u) g t hg).mpr
    rw [P.wordsEta]
    exact hv

theorem endsPairCore (h : ∀ j, j ≤ n → H j)
    (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (mov : ∃ a, P.mobile y a) : P.Pair y := by
  classical
  let D := decide (∃ a, P.NewChoice y a)
  let J := decide (∃ a, P.unmoved y a)
  have dh : D = true ↔ ∃ a, P.NewChoice y a := decide_eq_true_iff
  have jh : J = true ↔ ∃ a, P.unmoved y a := decide_eq_true_iff
  have q := Rim.palettePath Flip.symm D J P.leftBackwards (P.inner_path (h _ (Nat.le_refl _)))
    (P.noBackwards c bare) (P.headPartition h c)
  have e := P.printExpansion _ (P.printable (T:=P.RedHead f) c mov dh jh)
  exact (e.ends q (Rim.sym Flip.symm) (StripAdj.symmOf Flip.symm)
    (P.firstPrint c) (P.lastPrint y) (.inr (P.lastAlone y))).congr
    (P.stampsCover c bare dh jh)

theorem endsPair {k m : Nat} (Q : ClockFrame k m)
    (h : ∀ j, j ≤ k+1+m → H j) {w : Nat} {y : State m} {f : Fin (k+1)}
    (c : Q.Crossing w y f) (bare : ¬ Q.InternalCross)
    (movesFirst : ∃ a ∈ Q.G.labels Q.root, (Q.net Q.X).head 0 a ≠ (Q.net y).head 0 a) :
    Q.Pair y := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 Q.hk).elim
  | succ n =>
    obtain ⟨a,ha,ne⟩ := movesFirst
    exact Q.endsPairCore (fun j hj => h j (by omega)) c bare ⟨a,Q.mobileOf ha ne⟩

end Pivot.ClockFrame
