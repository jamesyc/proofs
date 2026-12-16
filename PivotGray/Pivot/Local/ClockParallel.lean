module
public import Pivot.Local.ClockAlias

/-!
# Two first steps with a common head

Redirect exits of opposite colours to the second position. One class
is clockwise, the other is a reverse one-ended line. On the latter
class the three initial labels form equal triangles.
-/
@[expose] public section
namespace Pivot
namespace Line
variable {k : Nat} (G : Line (k+1)) (hk : 0 < k) {l r : State (k+1)}

/-- Positions are numbered from zero. The new sink records the
genuine exit when live, and the removed first vertex otherwise. -/
noncomputable def liveSide := G.redirect (removeFirst k) ⟨0,hk⟩ (· = none)
noncomputable def avoidSide := G.redirect (removeFirst k) ⟨0,hk⟩ (· ≠ none)

theorem side_partition (x : State k) :
    (liveSide G hk).Valid x ∨ (avoidSide G hk).Valid x ↔
      (G.exterior (removeFirst k)).Valid x := by
  rw [liveSide,avoidSide,Net.redirect_valid,Net.redirect_valid,← and_or_left]
  exact and_iff_left (Classical.em _)

theorem side_disjoint {x : State k} (a : (avoidSide G hk).Valid x)
    (b : (liveSide G hk).Valid x) : False := by
  rw [liveSide,Net.redirect_valid] at b
  rw [avoidSide,Net.redirect_valid] at a
  exact a.2 b.2

theorem firstLive {q : Nat} (mem : q ∈ G.labels 0)
    (choice : G.head 0 q = some (⟨0,hk⟩ : Fin k).succ) (x : State k) :
    G.Valid (addFirst q x) ↔ (liveSide G hk).Valid x := by
  rw [first_head_eq,choice,liveSide,Net.redirect_valid]
  exact and_congr_right (fun _ => and_iff_right mem)

theorem side_left (hl : Left G l) :
    Left (avoidSide G hk) (l ∘ Fin.succ) := by
  intro i
  refine ⟨(hl _).1,?_⟩
  by_cases pos : 0 < i.val
  · let j : Fin k := ⟨i.val-1,by omega⟩
    have e : G.head i.succ (l i.succ) = some j.succ :=
      (hl _).2.trans (by simp [leftHead,j,Fin.ext_iff]; omega)
    exact (G.redirect_hi (removeFirst k) ⟨0,hk⟩ (· ≠ none) (i := j) (j := i) e).trans
      (by simp [leftHead,pos,j])
  · have e : G.head i.succ (l i.succ) = some 0 :=
      (hl _).2.trans (by simp [leftHead,Fin.ext_iff]; omega)
    exact (G.redirect_lo (removeFirst k) ⟨0,hk⟩ (· ≠ none) (i := 0) (j := i) e).trans
      (by simp [Split.gate,leftHead,pos])

theorem side_backward (hl : Left G l) :
    Backward (liveSide G hk) (l ∘ Fin.succ) := by
  intro i pos
  let j : Fin k := ⟨i.val-1,by omega⟩
  have e : G.head i.succ (l i.succ) = some j.succ :=
    (hl _).2.trans (by simp [leftHead,j,Fin.ext_iff]; omega)
  exact ⟨(hl _).1,(G.redirect_hi (removeFirst k) ⟨0,hk⟩ (· = none) (i := j) (j := i) e).trans
    (by simp [leftHead,pos,j])⟩

theorem side_forward (test : Option (Fin 1) → Prop) (hr : Right G r) :
    Forward (G.redirect (removeFirst k) ⟨0,hk⟩ test) (r ∘ Fin.succ) := by
  intro i lt
  let j : Fin k := ⟨i.val+1,lt⟩
  have e : G.head i.succ (r i.succ) = some j.succ :=
    (hr _).2.trans (by simp [rightHead,lt,j])
  exact ⟨(hr _).1,(G.redirect_hi (removeFirst k) ⟨0,hk⟩ test (i := j) (j := i) e).trans
    (by simp [rightHead,lt,j])⟩

theorem side_right (hr : Right G r) :
    Right (liveSide G hk) (r ∘ Fin.succ) := by
  intro i
  by_cases lt : i.val+1 < k
  · exact side_forward G hk _ hr i lt
  have e : G.head i.succ (r i.succ) = none := (hr _).2.trans (by simp [rightHead,lt])
  exact ⟨(hr _).1,(G.redirect_none (removeFirst k) ⟨0,hk⟩ (· = none) (j := i) e).trans
    (by simp [rightHead,lt,Split.gate])⟩

theorem side_closing (hr : Right G r) :
    Closing (avoidSide G hk) (r ∘ Fin.succ) := by
  intro i last
  have e : G.head i.succ (r i.succ) = none := (hr _).2.trans (by simp [rightHead,last])
  exact ⟨(hr _).1,(G.redirect_none (removeFirst k) ⟨0,hk⟩ (· ≠ none) (j := i) e).trans
    (by simp [Split.gate])⟩

theorem side_avoid_path (hl : Left G l) (hr : Right G r) (h : B k) :
    ∃ y : State k, Flip y (r ∘ Fin.succ) ∧
      Hamilton (avoidSide G hk).Valid Flip (l ∘ Fin.succ) y := by
  have f : Forward (avoidSide G hk) (r ∘ Fin.succ) := side_forward G hk _ hr
  have c := side_closing G hk hr
  have diff : ∀ i, (l ∘ Fin.succ) i ≠ (r ∘ Fin.succ) i := by
    intro i e
    exact left_right_ne (Nat.succ_lt_succ hk) ((hl _).2.symm.trans
      ((congrArg (G.head i.succ) e).trans (hr _).2))
  obtain ⟨y,br,p⟩ := h _ _ _ (side_left G hk hl) f c diff
  exact ⟨y,(break_flip _ f c br).symm,p⟩

theorem side_live_path (hl : Left G l) (hr : Right G r) (h : A k) :
    ∃ y, Hamilton (liveSide G hk).Valid Flip (r ∘ Fin.succ) y :=
  reverseA _ h (side_backward G hk hl) (side_right G hk hr)

end Line

open Line
namespace ClockFrame
variable {k m : Nat} (P : ClockFrame k m) {w : Nat}

theorem threeNet (hw : P.three w) (y : State m) {z : State (k+1)}
    (hz : (P.net y).Valid z) :
    z 0 = P.L 0 ∨ z 0 = P.C 0 ∨ z 0 = w := by
  refine hw _ (hz.1 0) ?_
  intro loop
  exact Line.cannot_loop _ hz 0 (P.headInside (i := 0) (j := 0) loop)

theorem firstStep (y : State m) :
    (P.net y).head 0 (P.C 0) = some (⟨0,P.hk⟩ : Fin k).succ :=
  P.headInside (i := 0) (j := (⟨0,P.hk⟩ : Fin k).succ) P.straight_root

theorem secondStep (y : State m) (ww : P.G.head P.root w = P.G.head P.root (P.c P.root)) :
    (P.net y).head 0 w = some (⟨0,P.hk⟩ : Fin k).succ :=
  P.headInside (i := 0) (j := (⟨0,P.hk⟩ : Fin k).succ) (ww.trans P.straight_root)

def twinR (w : Nat) := addFirst w P.tailR

theorem triangleMark (h : ∀ j, j ≤ k → H j) (labels : P.three w)
    (use : P.usable w) (ww : P.G.head P.root w = P.G.head P.root (P.c P.root))
    (y : State m) :
    Marked (P.net y).Valid Flip P.L P.R (P.twinR w) P.R := by
  let G := P.net y
  let live := liveSide G P.hk
  let avoid := avoidSide G P.hk
  let f : State k × Nat → State (k+1) := fun z => addFirst z.2 z.1
  have u : Exit G 0 (P.L 0) := ⟨(P.intL y _).1,(P.intL y _).2⟩
  have v := firstLive G P.hk (q := P.C 0) (P.c_mem _) (P.firstStep y)
  have v' := firstLive G P.hk (q := w) use.1 (P.secondStep y ww)
  have eL : addFirst (P.L 0) (P.L ∘ Fin.succ) = P.L := addFirst_eta _
  have eR : addFirst (P.C 0) P.tailR = P.R := by rw [← P.R0];exact addFirst_eta _
  have lw : P.L 0 ≠ w := Ne.symm use.2.2.1
  have lc : P.L 0 ≠ P.C 0 := P.diff _
  obtain ⟨s,se,pre⟩ := side_avoid_path G P.hk (P.intL y) (P.intR y) (oneEndedB P.hk h)
  obtain ⟨t,livePath⟩ := side_live_path G P.hk (P.intL y) (P.intR y) (oneEndedA h)
  have tri := livePath.markedTriangle Flip.symm lw lc use.2.2.2
  let Q := ProductRows live.Valid [P.L 0,w,P.C 0]
  have after : Marked (ImageOf f Q) Flip P.center P.R (P.twinR w) P.R := by
    have inj : ∀ x, Q x → ∀ y, Q y → f x = f y → x = y :=
      fun _ _ _ _ eq => Prod.ext (addFirst_inj eq).2 (addFirst_inj eq).1
    have step : ∀ x, Q x → ∀ y, Q y → StripAdj Flip x y → Flip (f x) (f y) := by
      rintro ⟨x,i⟩ _ ⟨z,j⟩ _ e
      change (Flip x z ∧ i = j) ∨ (x = z ∧ i ≠ j) at e
      rcases e with ⟨e,rfl⟩ | ⟨rfl,n⟩
      · exact rest_flip _ e
      · exact first_flip _ n
    have g := Detour.imageMark (S := ImageOf f Q) tri f inj step (fun _ => Iff.rfl)
    change Marked _ _ P.center (addFirst (P.C 0) P.tailR) (P.twinR w) (addFirst (P.C 0) P.tailR) at g
    rw [eR] at g
    exact g
  have first := pre.push (addFirst (P.L 0)) (Q := Flip)
    (fun _ _ _ _ e => (addFirst_inj e).2) (fun _ _ _ _ e => rest_flip _ e)
  rw [eL] at first
  refine (first.joinMarked after ?_ (rest_flip _ se)).congr ?_
  · rintro _ ⟨x,hx,rfl⟩ ⟨⟨z,b⟩,hz,eq⟩
    have zx := (addFirst_inj eq).2
    change z = x at zx
    subst z
    exact side_disjoint _ _ hx hz.1
  · intro z
    constructor
    · rintro (⟨x,hx,rfl⟩|⟨⟨x,b⟩,hx,rfl⟩)
      · exact (first_valid _ u _).mpr ((side_partition G P.hk x).mp (.inr hx))
      · have m : b ∈ [P.L 0,w,P.C 0] := hx.2
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl | rfl
        · exact (first_valid _ u _).mpr ((side_partition G P.hk x).mp (.inl hx.1))
        · exact (v' x).mpr hx.1
        · exact (v x).mpr hx.1
    · intro hz
      let x := z ∘ Fin.succ
      have eq : addFirst (z 0) x = z := addFirst_eta _
      have val : G.Valid (addFirst (z 0) x) := by rw [eq]; exact hz
      rcases P.threeNet labels y hz with m|m|m
      · rw [m] at eq val
        rcases (side_partition G P.hk x).mpr ((first_valid _ u _).mp val) with a|b
        · exact .inr ⟨(x,P.L 0),⟨a,by simp⟩,eq⟩
        · exact .inl ⟨x,b,eq⟩
      · rw [m] at eq val
        exact .inr ⟨(x,P.C 0),⟨(v x).mp val,by simp⟩,eq⟩
      · rw [m] at eq val
        exact .inr ⟨(x,w),⟨(v' x).mp val,by simp⟩,eq⟩

/-- The final row contains exactly the displayed triangle and the
first-exit layer with its centre deleted. -/
theorem lastTriangle (h : ∀ j, j ≤ k+1+m → H j) (simple : P.SimpleLast)
    (thin : P.Slim w) (labels : P.three w) (use : P.usable w)
    (ww : P.G.head P.root w = P.G.head P.root (P.c P.root))
    (z : State (k+1)) :
    ((z = P.R ∨ z = P.center ∨ z = P.twinR w) ∨ (P.fixed P.B z ∧ z ≠ P.center)) ↔
      (P.net P.B).Valid z := by
  have valid := (P.prefixPath (h _ (by omega)) P.B).ends.2
  have center := (P.fixedPath (h _ (by omega)) P.B).ends.2.1
  have hb := (P.ext (h _ (by omega))).ends.2
  have eR : addFirst (P.C 0) P.tailR = P.R := by rw [← P.R0];exact addFirst_eta _
  have live := firstLive (P.net P.B) P.hk (q := P.C 0) (P.c_mem _) (P.firstStep P.B)
  have live' := firstLive (P.net P.B) P.hk (q := w) use.1 (P.secondStep P.B ww)
  constructor
  · rintro ((rfl|rfl|rfl)|hz)
    · exact valid
    · exact center
    · exact (live' _).mpr ((live _).mp (by rw [eR]; exact valid))
    · exact hz.1.1
  intro hz
  by_cases init : z 0 = P.L 0
  · by_cases eq : z = P.center
    · exact .inl (.inr (.inl eq))
    · exact .inr ⟨⟨hz,init⟩,eq⟩
  have active : ¬ Exit (P.net P.B) 0 (z 0) := by
    intro ex
    rcases (P.threeNet labels P.B hz).resolve_left init with eq|eq
    · have f := ex.2; rw [eq,P.firstStep] at f; contradiction
    · have f := ex.2; rw [eq,P.secondStep _ ww] at f; contradiction
  have tailEq := P.rigidTail simple thin hb simple.2
    (fun i ip lt _ ha => P.straightUnique thin i ip lt ha) hz active
  have eta := addFirst_eta z
  rw [tailEq] at eta
  rcases (P.threeNet labels P.B hz).resolve_left init with eq|eq
  · rw [eq,eR] at eta; exact .inl (.inl eta.symm)
  · rw [eq] at eta; exact .inl (.inr (.inr eta.symm))

theorem twoStepPair (h : ∀ j, j ≤ k+1+m → H j) (simple : P.SimpleLast)
    (thin : P.Slim w) (labels : P.three w) (use : P.usable w)
    (ww : P.G.head P.root w = P.G.head P.root (P.c P.root)) : P.LastPair := by
  intro y _ _ _
  have a := (P.triangleMark (fun j hj => h j (by omega)) labels use ww y).reverse Flip.symm
  let F := (P.net y).Valid
  let tri := fun z => z = P.R ∨ z = P.center ∨ z = P.twinR w
  have marked : Marked (fun z : State (k+1) × Bool => F z.1 ∧ z.2 = false)
      (StripAdj Flip) (P.R,false) (P.L,false) (P.R,false) (P.twinR w,false) := by
    apply Detour.imageMark a (fun z => (z,false))
    · exact fun _ _ _ _ e => congrArg Prod.fst e
    · exact fun _ _ _ _ e => .inl ⟨e,rfl⟩
    · rintro ⟨z,b⟩; cases b <;> simp [F]
  have rc : Flip P.R P.center := by
    have e : addFirst (P.R 0) P.tailR = P.R := addFirst_eta _
    have edge := first_flip P.tailR (Ne.symm P.LR0)
    rw [e] at edge; exact edge
  have cw : Flip P.center (P.twinR w) := first_flip _ (Ne.symm use.2.2.1)
  have rw' : P.R ≠ P.twinR w := by
    intro e
    have f := congrFun e 0
    rw [P.R0,twinR,addFirst_zero] at f
    exact use.2.2.2 f.symm
  have block : Hamilton tri Flip P.R (P.twinR w) := by
    have pair := (Hamilton.singleton P.center Flip).join (Hamilton.singleton (P.twinR w) Flip)
      (fun _ a b => cw.ne (a.symm.trans b)) cw
    exact (Hamilton.singleton P.R Flip).join pair
      (by rintro _ rfl (eq|eq); exact rc.ne eq; exact rw' eq) rc
  have lead := marked.splice (block.rail true)
    (fun _ l r => Bool.noConfusion (l.2.symm.trans r.2))
    (.inr ⟨rfl,by simp⟩) (.inr ⟨rfl,by simp⟩)
  have endPath := P.omitCenter (h _ (by omega))
  refine (lead.join (endPath.rail true) ?_ (.inr ⟨rfl,by simp⟩)).congr ?_
  · rintro z (l|t) ⟨⟨v,off⟩,bt⟩
    · exact Bool.noConfusion (l.2.symm.trans bt)
    have eq := v.2
    rcases t.1 with u|u|u
    · rw [u] at eq; exact P.LR0 eq.symm
    · exact off u
    · rw [u,twinR,addFirst_zero] at eq;exact use.2.2.1 eq
  · rintro ⟨z,b⟩
    cases b
    · simp [Double,F]
    · simpa [Double,tri] using P.lastTriangle h simple thin labels use ww z

theorem twoStep (h : ∀ j, j ≤ k+1+m → H j) (simple : P.SimpleLast)
    (thin : P.Slim w) (labels : P.three w) (use : P.usable w)
    (ww : P.G.head P.root w = P.G.head P.root (P.c P.root)) : P.Goal :=
  P.ofLastPair h (P.twoStepPair h simple thin labels use ww)

end ClockFrame

namespace Line

/-- The only outstanding case at this stage has a first label pointing
to a position strictly beyond the last genuine exit. -/
def CrossingClock (n : Nat) : Prop :=
  ∀ k m, k+1+m = n → ∀ (P : ClockFrame k m) (w : Nat), P.SimpleLast →
    P.Slim w → P.long w → (∃ j, P.G.head P.root w = some (P.D.hi j)) → P.Goal

theorem oneClock_of_crossing {n : Nat} (h : ∀ j, j ≤ n → H j)
    (full : ∀ j, j < n → FullClock j) (crossing : CrossingClock n) : OneClock n := by
  apply oneClock_of_residual h full
  intro k m eq P simple
  subst n
  refine P.reduce h ?_ simple
  intro Q w clean ch slim
  rcases Q.firstChoices clean ch slim with ⟨jump,toOut⟩ | ⟨labels,other⟩
  · exact crossing k m rfl Q w clean slim jump toOut
  rcases other with ⟨nj,rfl⟩ | ⟨use,exit|step⟩
  · exact Q.plainCase h clean nj slim
  · exact Q.twoE h labels use exit
  · exact Q.twoStep h clean slim labels use step

end Line
end Pivot
