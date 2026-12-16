module
public import Pivot.Local.Chromatic
public import Pivot.Local.Chord

/-!
# Restoring the labels over the circular corridor

The first exit and the first ordinary step have singleton fibres.
All other usable first labels lead to the terminal vertex and have
the same image, the letter A. An arbitrary number of such labels is
handled by a single expansion.
-/
@[expose] public section
namespace Pivot.ClockFrame
open Line Corridor

variable {n m : Nat} (P : ClockFrame (n+1) m) {w : Nat} {y : State m}
    {f : Fin (n+2)} {z : State n} {a : Nat} {x : State (n+2)}

def eligible (a : Nat) := a ∈ P.G.labels P.root ∧ P.G.head P.root a ≠ some P.root
def ink (a : Nat) : Letter :=
  if a = P.L 0 then .X else if a = P.R 0 then .P else .A

def duplicates (t : State n × Letter) (x : State (n+2)) :=
  ∃ a, P.eligible a ∧ P.ink a = t.2 ∧ P.pack t.1 a = x

theorem inkLeft : P.ink a = .X ↔ a = P.L 0 := by
  unfold ink; split <;> simp [*] <;> split <;> simp

theorem inkRight : P.ink a = .P ↔ a = P.R 0 := by
  unfold ink; split
  · rename_i h; simp [h,P.LR0]
  · split <;> simp [*]

theorem eligibleLeft : P.eligible (P.L 0) :=
  ⟨(P.left _).1,by rw [P.L0,P.left_root];simp⟩

theorem eligibleRight : P.eligible (P.R 0) := by
  rw [P.R0,P.C0]
  exact ⟨P.c_mem _,by rw [P.straight_root];simp [root]⟩

theorem eligibleOf (hx : (P.net P.X).Valid x) : P.eligible (x 0) :=
  ⟨hx.1 0,fun e => cannot_loop _ hx 0 (P.headInside (i := 0) (j := 0) e)⟩

theorem canName (c : P.Crossing w y f) (d : Letter) :
    ∃ a, P.eligible a ∧ P.ink a = d := by
  cases d with
  | X => exact ⟨_,P.eligibleLeft,P.inkLeft.mpr rfl⟩
  | P => exact ⟨_,P.eligibleRight,P.inkRight.mpr rfl⟩
  | A =>
    have hw := P.long_usable _ c.jump
    exact ⟨w,⟨hw.1,hw.2.1⟩,by simp [ink,P.L0,P.R0,P.C0,hw.2.2.1,hw.2.2.2]⟩

theorem firstCrosses (c : P.Crossing w y f) (ha : P.eligible a)
    (nl : a ≠ P.L 0) (nr : a ≠ P.R 0) : P.Cross 0 a := by
  refine ⟨ha.1,?_⟩
  change ∃ j, P.G.head P.root a = some (P.D.hi j)
  cases e : P.G.head P.root a with
  | none => exact (nl (P.firstDistinct c ha.1 (P.left _).1 (e.trans P.left_root.symm))).elim
  | some s =>
    rcases P.D.onto s with ⟨i,rfl⟩|⟨j,rfl⟩
    · have gt : 0 < i.val := Nat.pos_of_ne_zero fun h => ha.2
        (e.trans (congrArg some (Fin.ext h)))
      by_cases one : i.val = 1
      · apply False.elim
        apply nr
        rw [P.R0,P.C0]
        apply P.firstDistinct c ha.1 (P.c_mem _)
        rw [P.straight_root]
        exact e.trans (congrArg some (Fin.ext one))
      · exact (P.noJumpInside c.simple 0 i (by simp; omega) a ha.1 e).elim
    · exact ⟨j,rfl⟩

theorem boardExit (c : P.Crossing w y f) (ha : P.eligible a) (nr : a ≠ P.R 0) :
    Exit P.board 0 a := by
  refine ⟨ha.1,?_⟩
  by_cases nl : a = P.L 0
  · subst a
    exact (P.board_left 0).2
  · change (terminal (n+1)).outside ((P.net P.X).head 0 a) = none
    rw [P.crossX (P.firstCrosses c ha nl nr)]
    exact (terminal (n+1)).outside_lo 0

theorem boardStep (hn : 0 < n) :
    P.board.head 0 (P.R 0) = some (⟨0,hn⟩ : Fin n).succ :=
  (P.board_right 0).2.trans (by simp [rightHead,hn])

theorem packLive (c : P.Crossing w y f) (hn : 0 < n) :
    P.Down P.X (P.pack z (P.R 0)) ↔ P.Arch z := by
  rw [P.pack_valid,first_head_eq,P.boardStep hn,and_iff_right (show P.R 0 ∈ P.board.labels 0 from (P.board_right 0).1)]
  change P.mids.Valid z ∧ P.board.dest (removeFirst n) z ⟨0,hn⟩ = none ↔ _
  constructor
  · exact fun h => (P.activeArch c hn h.1).mp h.2
  · intro h
    have valid : P.mids.Valid z := by
      rcases h with rfl|⟨_,hv,_⟩
      · let G : Chain n := ⟨P.mids.labels,P.mids.head,P.innerL,P.innerR,
          fun i => (P.inner_left i).1,fun i => (P.inner_right i).1,
          P.inner_diff,fun i => (P.inner_left i).2,fun i => (P.inner_right i).2⟩
        exact G.valid_right
      · exact hv
    exact ⟨valid,(P.activeArch c hn valid).mpr h⟩

theorem packCell (h : H n) (c : P.Crossing w y f) (hn : 0 < n)
    (ha : P.eligible a) :
    P.Down P.X (P.pack z a) ↔ Cell P.Arch P.Wall (z,P.ink a) := by
  change _ ↔ P.Arch z ∨ P.Wall z ∧ Rail (P.ink a)
  by_cases r : a = P.R 0
  · subst a
    rw [P.packLive c hn]
    exact ⟨Or.inl,fun h => h.resolve_right (fun e => e.2.neP (P.inkRight.mpr rfl))⟩
  · have rail : Rail (P.ink a) := Rail.of_neP (fun e => r (P.inkRight.mp e))
    rw [P.pack_valid,first_valid _ (P.boardExit c ha r),and_iff_left rail]
    exact (P.innerPartition h c _).symm

theorem duplicatesLeft (z : State n) :
    P.duplicates (z,.X) (P.pack z (P.L 0)) :=
  ⟨_,P.eligibleLeft,P.inkLeft.mpr rfl,rfl⟩

theorem duplicatesRight :
    P.duplicates (P.innerR,.P) P.R :=
  ⟨_,P.eligibleRight,P.inkRight.mpr rfl,P.pack_right⟩

theorem singleLeft (z : State n) (x : State (n+2)) (hx : P.duplicates (z,.X) x) :
    x = P.pack z (P.L 0) := by
  obtain ⟨a,_,e,rfl⟩ := hx
  rw [P.inkLeft.mp e]

theorem singleRight (x : State (n+2)) (hx : P.duplicates (P.innerR,.P) x) :
    x = P.R := by
  obtain ⟨a,_,e,rfl⟩ := hx
  rw [P.inkRight.mp e]
  exact P.pack_right

theorem duplicatesUnique {t u : State n × Letter}
    (ht : P.duplicates t x) (hu : P.duplicates u x) : t = u := by
  obtain ⟨a,_,ea,rfl⟩ := ht
  obtain ⟨b,_,eb,eq⟩ := hu
  obtain ⟨e,rfl⟩ := P.pack_inj eq
  exact Prod.ext e.symm (ea.symm.trans eb)

theorem duplicateExpansion (c : P.Crossing w y f) (V : State n × Letter → Prop) :
    Fibre.Expansion V (StripAdj Flip) P.duplicates Flip := by
  refine ⟨fun _ _ _ _ _ => P.duplicatesUnique,?_,?_⟩
  · rintro t _ _ ⟨a,ha,ea,rfl⟩
    obtain ⟨X,_,mem⟩ := nodupSelect (P.G.labels P.root)
      (fun b => P.G.head P.root b ≠ some P.root ∧ P.ink b = t.2)
    obtain ⟨b,hb,path⟩ := cliqueFrom X ((mem a).mpr ⟨ha.1,ha.2,ea⟩)
    obtain ⟨mb,nb,eb⟩ := (mem b).mp hb
    refine ⟨_,⟨b,⟨mb,nb⟩,eb,rfl⟩,?_⟩
    apply path.map (P.pack t.1) (fun _ _ _ _ e => (P.pack_inj e).2)
      (fun _ _ _ _ ne => P.pack_step (.inr ⟨rfl,ne⟩))
    intro x
    constructor
    · rintro ⟨d,hd,ed,rfl⟩
      exact ⟨d,(mem _).mpr ⟨hd.1,hd.2,ed⟩,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨md,nd,ed⟩ := (mem d).mp hd
      exact ⟨d,⟨md,nd⟩,ed,rfl⟩
  · rintro t _ u _ e _ ⟨a,ha,ea,rfl⟩
    rcases e with ⟨step,d⟩|⟨eq,d⟩
    · exact ⟨_,⟨a,ha,ea.trans d,rfl⟩,P.pack_step (.inl ⟨step,rfl⟩)⟩
    · obtain ⟨b,hb,eb⟩ := P.canName c u.2
      have ne : a ≠ b := by rintro rfl; exact d (ea.symm.trans eb)
      exact ⟨_,⟨b,hb,eb,rfl⟩,P.pack_step (.inr ⟨eq,ne⟩)⟩

theorem duplicateCover (h : H n) (c : P.Crossing w y f) (hn : 0 < n)
    (x : State (n+2)) :
    (∃ t, Cell P.Arch P.Wall t ∧ P.duplicates t x) ↔ P.Down P.X x := by
  constructor
  · rintro ⟨⟨z,d⟩,ht,a,ha,e,rfl⟩
    change P.ink a = d at e
    subst d
    exact (P.packCell h c hn ha).mpr ht
  · intro dx
    have ha := P.eligibleOf dx.1
    refine ⟨(P.slice x,P.ink (x 0)),(P.packCell h c hn ha).mp ?_,_,ha,rfl,P.pack_down dx⟩
    rw [P.pack_down dx]
    exact dx

theorem duplicateGapCover (h : H n) (c : P.Crossing w y f) (hn : 0 < n)
    {u : State (n+2)} (hu : P.Up P.X u) (x : State (n+2)) :
    (∃ t, Without (Cell P.Arch P.Wall) (P.slice u) t ∧ P.duplicates t x) ↔
    P.Down P.X x ∧ x ≠ P.force u := by
  have e : P.pack (P.slice u) (P.L 0) = P.force u := by
    rw [← P.upFirst c P.validX hu,P.pack_eta]
  rw [← P.duplicateCover h c hn,← e]
  constructor
  · rintro ⟨t,⟨ht,ne⟩,hx⟩
    exact ⟨⟨t,ht,hx⟩,fun h => ne (P.duplicatesUnique hx (h.symm ▸ P.duplicatesLeft _))⟩
  · rintro ⟨⟨t,ht,hx⟩,ne⟩
    refine ⟨t,⟨ht,?_⟩,hx⟩
    rintro rfl
    exact ne (P.singleLeft _ _ hx)

end Pivot.ClockFrame

