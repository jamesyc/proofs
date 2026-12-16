module
public import Pivot.Local.SwitchPath
public import Pivot.Local.TailDetour

/-!
# A common prefix ending at the terminal clique

Separate all states over the rightmost interior assignment with the
terminal exit taken. The remaining lower sheet consists of two rails,
up to copies of labels. The separated clique contains a triangle.
-/

@[expose] public section
namespace Pivot.ClockFrame
open Line Corridor

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {x u : State (n+2)} {a : Nat} {z : State n}

def Body (x : State (n+2)) := P.Down P.X x ∧ P.slice x ≠ P.innerR
def Tip (x : State (n+2)) := P.Down P.X x ∧ P.slice x = P.innerR

theorem packSlice (z : State n) (a : Nat) : P.slice (P.pack z a) = z :=
  funext (P.pack_inner z a)

theorem forceSlice (x : State (n+2)) : P.slice (P.force x) = P.slice x := by
  rw [← P.pack_eta,P.packSlice]

theorem bodyCover (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (x : State (n+2)) :
    (∃ t, Plain (fun z => P.mids.Valid z ∧ z ≠ P.innerR) t ∧ P.duplicates t x) ↔ P.Body x := by
  constructor
  · rintro ⟨⟨z,d⟩,⟨⟨valid,ne⟩,rail⟩,a,ha,ea,rfl⟩
    refine ⟨(P.packBare c bare ha).mpr ⟨valid,?_⟩,?_⟩
    · intro e
      exact (rail.neP (ea.symm.trans (P.inkRight.mpr e))).elim
    · rw [P.packSlice];exact ne
  · rintro ⟨hx,ne⟩
    have ha := P.eligibleOf hx.1
    refine ⟨(P.slice x,P.ink (x 0)),⟨⟨P.validSlice hx,ne⟩,Rail.of_neP ?_⟩,
      _,ha,rfl,P.pack_down hx⟩
    intro e
    exact ne (((P.packBare (z := P.slice x) c bare ha).mp
      (by rw [P.pack_down hx];exact hx)).2 (P.inkRight.mp e))

theorem bodyPath (h : H n) (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (pos : 0 < n) (hu : P.Up P.X u) :
    ∃ z a, Hamilton P.Body Flip (P.force u) (P.pack z a) ∧
      Flip z P.innerR ∧ P.eligible a ∧ a ≠ P.R 0 := by
  have ne : P.innerR ≠ P.innerL := fun e =>
    P.inner_diff ⟨0,pos⟩ (congrFun e.symm ⟨0,pos⟩)
  obtain ⟨z,edge,rows⟩ := ((P.inner_path h).rev Flip.symm).uncons ne
  have here : P.mids.Valid (P.slice u) ∧ P.slice u ≠ P.innerR := by
    have val := P.validSlice (P.forceDown hu)
    rw [P.forceSlice] at val
    exact ⟨val,fun e => P.obstruct c pos hu (e.symm ▸ P.rightClear)⟩
  obtain ⟨b,rail,p⟩ := ordinaryTo rows here Flip.symm (i := .X) (.inl rfl)
  obtain ⟨v,⟨a,ha,ea,ev⟩,path⟩ := (P.duplicateExpansion c _).lift p (P.duplicatesLeft _)
  have start : P.pack (P.slice u) (P.L 0) = P.force u := by
    rw [← P.upFirst c P.validX hu,P.pack_eta]
  change P.pack z a = v at ev
  rw [start,← ev] at path
  exact ⟨z,a,path.congr (P.bodyCover c bare),Flip.symm edge,ha,
    fun e => rail.neP (ea.symm.trans (P.inkRight.mpr e))⟩

theorem tipCell (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (ha : P.eligible a) : P.Tip (P.pack P.innerR a) :=
  ⟨(P.packBare c bare ha).mpr ⟨P.innerValidRight,fun _ => rfl⟩,P.packSlice _ _⟩

theorem tipClique (c : P.Crossing w y f) (bare : ¬ P.InternalCross)
    (ha : P.eligible a) (ne : a ≠ P.R 0) :
    Hamilton P.Tip Flip (P.pack P.innerR a) P.R := by
  obtain ⟨A,_,mem⟩ := nodupSelect (P.G.labels P.root) (fun a => P.G.head P.root a ≠ some P.root)
  have path := clique A ((mem _).mpr ha) ((mem _).mpr P.eligibleRight) ne
  have q := path.map (P.pack P.innerR) (U := P.Tip) (Q := Flip)
    (fun _ _ _ _ e => (P.pack_inj e).2) (fun _ _ _ _ e => P.pack_step (.inr ⟨rfl,e⟩))
  rw [P.pack_right] at q
  apply q
  intro t
  constructor
  · rintro ⟨hx,eq⟩
    exact ⟨t 0,(mem _).mpr (P.eligibleOf hx.1),by rw [← eq];exact P.pack_down hx⟩
  · rintro ⟨d,hd,rfl⟩
    exact P.tipCell c bare ((mem _).mp hd)

theorem tipOdd (c : P.Crossing w y f) (bare : ¬ P.InternalCross) :
    OddEdge P.Tip Flip := by
  obtain ⟨b,hb,eb⟩ := P.canName c .A
  have lb : P.L 0 ≠ b := by
    intro e; have := (P.inkLeft.mpr e.symm).symm.trans eb; contradiction
  have rb : P.R 0 ≠ b := by
    intro e; have := (P.inkRight.mpr e.symm).symm.trans eb; contradiction
  have step : ∀ {a b}, a ≠ b → Flip (P.pack P.innerR a) (P.pack P.innerR b) :=
    fun e => P.pack_step (.inr ⟨rfl,e⟩)
  have lr := step P.LR0
  have left := step lb
  have right := step rb
  exact OddEdge.ofTriangle (P.tipCell c bare P.eligibleLeft) (P.tipCell c bare P.eligibleRight)
    (P.tipCell c bare hb) lr.ne right.ne left.ne lr right left

theorem tipRemainder (h : ∀ j, j ≤ n+1 → H j) (c : P.Crossing w y f)
    (bare : ¬ P.InternalCross) (nz : f ≠ 0) (hx : P.Switch y x) :
    Hamilton (fun z : State (n+2) × Bool => (P.net P.X).Valid z.1 ∧ z.1 ≠ P.L)
      (StripAdj Flip) (P.force x,true) (P.R,true) := by
  have pos : 0 < n := by
    have := c.below
    have eq : (0 : Fin (n+2)).val = 0 := rfl
    omega
  obtain ⟨u,up⟩ := P.upPath h c P.validX
  obtain ⟨z,a,body,edge,ha,ne⟩ := P.bodyPath (h _ (by omega)) c bare pos up.ends.2
  have start := up.join body (fun e he hp => P.apart _ e he hp.1) (P.upForceFlip up.ends.2)
  have finish := P.tipClique c bare ha ne
  obtain ⟨force,_,different⟩ := P.switchForce c hx
  have mid : P.Body (P.force x) := ⟨force,by rw [P.forceSlice]; exact P.switchOffRight c hx nz⟩
  have dis : ∀ z, P.Up P.X z ∨ P.Body z → P.Tip z → False := by
    rintro t (u|b) h
    · exact P.apart _ t u h.1
    · exact b.2 h.2
  have seam : Flip (P.pack z a) (P.pack P.innerR a) := P.pack_step (.inl ⟨edge,rfl⟩)
  have path := start.detourSuffix finish dis seam Flip.symm (P.tipOdd c bare) (.inr mid) different
  apply path.congr
  intro t
  rw [← P.sheets,or_assoc]
  unfold Body Tip
  rw [← and_or_left, and_iff_left (Classical.em _).symm]

end Pivot.ClockFrame
