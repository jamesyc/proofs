module
public import Pivot.Chain.Shape

/-!
# Ordinary hosts and prescribed terminal cuts

We separate the two clockwise endpoint lemmas and the marked jump
lemma from their use in the size induction. A repeated first letter
can be restored last, producing all requested terminal cuts in the
same listing. No compatibility between independently chosen orders
is required.
-/
@[expose] public section
namespace Pivot
open Detour Line Defects

/-- The marked subcase of the two-ended clockwise lemma. -/
def JumpOrder (k : Nat) : Prop :=
  ∀ (P : Ring k) (e : Nat), P.LastExit e → P.EndsOnly e →
    ∀ t : Fin (k+1), 1 < t.val →
    (∃ a ∈ P.G.labels 0, P.G.head 0 a = some t) → P.SimpleUntil t →
    ∃ x y, P.K e x ∧ P.K e y ∧ Marked P.G.Valid Flip P.l P.E x y

namespace Ring
variable {k : Nat} (P : Ring k)

theorem wide_copy (wide : ¬ Binary P.G P.l P.c 0) (no : ¬ P.StartJump) :
    ∃ a b, P.Usable a ∧ b ∈ P.G.labels 0 ∧ b ≠ P.l 0 ∧ b ≠ P.c 0 ∧
      a ≠ b ∧ P.G.head 0 a = P.G.head 0 b := by
  have extra : ∃ b, P.Usable b ∧ b ≠ P.l 0 ∧ b ≠ P.c 0 := by
    apply Classical.byContradiction
    intro void
    apply wide
    intro b mb
    by_cases l : b = P.l 0
    · exact .inr (.inl l)
    by_cases c : b = P.c 0
    · exact .inr (.inr c)
    exact .inl (Classical.byContradiction (fun h => void ⟨b,⟨mb,h⟩,l,c⟩))
  obtain ⟨b,hb,l,c⟩ := extra
  cases h : P.G.head 0 b with
  | none => exact ⟨P.a,b,P.left_usable,hb.1,l,c,Ne.symm l,P.exit_a.2.trans h.symm⟩
  | some t =>
    have lt : ¬ 1 < t.val := fun ht => no ⟨t,ht,b,hb.1,h⟩
    have nz : t.val ≠ 0 := fun z => hb.2 (h.trans (congrArg some (Fin.ext z)))
    have hk := P.size
    refine ⟨P.c 0,b,P.step_usable,hb.1,l,c,Ne.symm c,?_⟩
    rw [(P.forward _ (by simp; omega)).2,h]
    simp [rightHead,show 0 < k by omega,Fin.ext_iff]
    omega

theorem only_or_internal (no : ∀ e, ¬ P.LastExit e) :
    onlyFirst P.G ∨ InternalExit P.G := by
  by_cases h : InternalExit P.G
  · exact .inr h
  left
  intro i e ex
  by_cases z : i.val = 0
  · exact z
  by_cases t : i = Fin.last k
  · subst i; exact (no _ ex).elim
  have ht : (Fin.last k).val = k := rfl
  exact (h ⟨i,by omega,by omega,e,ex⟩).elim

theorem clock_one (one : OneClock (k+1)) (inside : InternalExit P.G)
    (no : ∀ e, ¬ P.LastExit e) (choice : ¬ Binary P.G P.l P.c 0 ∨ ¬ HasJump P.G) :
    Hamilton P.G.Valid Flip P.l P.E := by
  have hk := P.size
  refine one P.G P.l P.c (by omega) P.left P.forward P.closing P.diff inside ?_ choice
  intro i hi
  have last : i = Fin.last k := Fin.ext (show i.val = k by omega)
  subst i; exact no

theorem clock_both (clock : FullClock (k+1)) {e : Nat} (he : P.LastExit e)
    (extra : InternalExit P.G ∨ HasJump P.G) : Hamilton P.G.Valid Flip P.l P.E := by
  have hk := P.size
  exact clock P.G P.l P.c (by omega) P.left P.forward P.closing P.diff
    ⟨Fin.last k,rfl,e,he⟩ extra

theorem ordinary (h : H k) (clock : FullClock (k+1)) (one : OneClock (k+1))
    (wide : ¬ Binary P.G P.l P.c 0) (reg : P.kind = none) :
    Hamilton P.G.Valid Flip P.l P.E := by
  by_cases term : ∃ e, P.LastExit e
  · obtain ⟨e,he⟩ := term
    by_cases extra : InternalExit P.G ∨ HasJump P.G
    · exact P.clock_both clock he extra
    obtain ⟨t,_⟩ := P.no_jump h (fun j => extra (.inr j)) (fun i => extra (.inl i))
      wide he (P.kind_none.mp reg (.F e))
    exact t.path
  have no : ∀ e, ¬ P.LastExit e := fun e he => term ⟨e,he⟩
  rcases P.only_or_internal no with only | ex
  · exact P.only_first h only (fun b => P.kind_none.mp reg (.A b))
  · exact P.clock_one one ex no (.inl wide)

theorem marked_no_start (h : H k) (clock : FullClock (k+1))
    (wide : ¬ Binary P.G P.l P.c 0) (reg : P.kind = none) {e : Nat} (he : P.LastExit e)
    (no : ¬ P.StartJump) : P.MarkedOrder P.LastExit P.l P.E := by
  by_cases extra : InternalExit P.G ∨ HasJump P.G
  · obtain ⟨a,b,ha,hb,hl,hc,ne,eq⟩ := P.wide_copy wide no
    let W := P.erase 0 b hl hc
    have survive : ∀ i : Fin (k+1), 0 < i.val → ∀ d ∈ P.G.labels i, d ∈ W.G.labels i := by
      intro i hi d md
      exact (P.erase_mem _ _).mpr ⟨md,fun eq => (by subst i; contradiction)⟩
    have hk := P.size
    have we : W.LastExit e := ⟨survive _ (by simp; omega) _ he.1,he.2⟩
    have rich : InternalExit W.G ∨ HasJump W.G := by
      rcases extra with ⟨i,hi,ti,u,hu⟩ | ⟨i,t,lt,u,mu,ut⟩
      · exact .inl ⟨i,hi,ti,u,survive i hi _ hu.1,hu.2⟩
      · have pos : 0 < i.val := by
          by_cases first : i = 0
          · subst i
            exact (no ⟨t,lt,u,mu,ut⟩).elim
          have : (0 : Fin (k+1)).val = 0 := rfl
          omega
        exact .inr ⟨i,t,lt,u,survive i pos u mu,ut⟩
    exact P.restore_first ha hb ne eq (P.outside_exit hl hc (by simp; omega) he)
      (W.clock_both clock we rich)
  exact P.no_jump h (fun j => extra (.inr j)) (fun i => extra (.inl i))
    wide he (P.kind_none.mp reg (.F e))

theorem marked_start (jumpOrder : JumpOrder k) {e : Nat} (he : P.LastExit e)
    (ends : P.EndsOnly e) {t : Fin (k+1)} (ht : 1 < t.val)
    (jump : ∃ a ∈ P.G.labels 0, P.G.head 0 a = some t) (simple : P.SimpleUntil t) :
    P.MarkedOrder P.LastExit P.l P.E := by
  obtain ⟨x,y,hx,hy,L,R,p,q,d,m,s⟩ := jumpOrder P e he ends t ht jump simple
  obtain ⟨l⟩ := Tour.exists_of p
  obtain ⟨r⟩ := Tour.exists_of q
  refine ⟨(l.join r d s).congr m,?_⟩
  intro j hj
  rw [P.ends_unique ends _ hj]
  exact ⟨x,y,Across.seam l.last r.head,hx,hy⟩

/-- Both allowable starts in the final row. -/
theorem right_paths (h : ∀ j, j ≤ k+1 → H j) {r : State (k+1)}
    (hr : Right P.G r) (eq : ∀ i : Fin (k+1), i.val < k → P.c i = r i) :
    Hamilton P.G.Valid Flip P.l r ∧ Hamilton P.G.Valid Flip P.E r := by
  have hk := P.size
  exact ⟨Line.full P.G (h _ (Nat.le_refl _)) (by omega) P.left hr,
    ER P.G (by omega) h P.left hr P.closing (fun i hi => eq i (by omega)) P.diff⟩

theorem marked_right (h : ∀ j, j ≤ k+1 → H j) {r : State (k+1)}
    (hr : Right P.G r) (eq : ∀ i : Fin (k+1), i.val < k → P.c i = r i)
    (wide : ¬ Binary P.G P.l P.c 0) (no : ¬ P.StartJump) :
    P.MarkedOrder P.LastExit P.l r ∧ P.MarkedOrder P.LastExit P.E r := by
  obtain ⟨a,b,ha,hb,hl,hc,ne,same⟩ := P.wide_copy wide no
  let W := P.erase 0 b hl hc
  have hk := P.size
  have right : Right W.G r := by
    intro i
    refine ⟨(P.erase_mem _ _).mpr ⟨(hr i).1,?_⟩,(hr i).2⟩
    intro e
    subst i; rw [← eq _ (by simp; omega)]
    exact Ne.symm hc
  have he : P.LastExit (r (Fin.last k)) :=
    ⟨(hr _).1,(hr _).2.trans (by simp [rightHead])⟩
  have outside := P.outside_exit (a := a) hl hc (by simp; omega) he
  obtain ⟨u,v⟩ := W.right_paths h right eq
  exact ⟨P.restore_first ha hb ne same outside u,P.restore_first ha hb ne same outside v⟩

theorem trim_right {A : Nat → Prop} {good : ∀ b, A b → P.ExtraFirst b}
    {r : State (k+1)} (hr : Right P.G r)
    (eq : ∀ i : Fin (k+1), i.val < k → P.c i = r i) :
    Right (P.trim A good).G r := by
  intro i
  refine ⟨(P.trim_mem _ _).mpr ⟨(hr i).1,?_⟩,(hr i).2⟩
  intro e h
  have hk := P.size
  subst i
  rw [← eq _ (by simp; omega)] at h
  exact P.step_nonexit (good _ h).2

theorem trim_empty {A : Nat → Prop} (good : ∀ b, A b → P.ExtraFirst b)
    (none : ∀ b, ¬ A b) : P.trim A good = P := by
  classical
  have keep : ∀ l : List Nat, l.filter (fun _ => true) = l :=
    fun _ => List.filter_eq_self.mpr (fun _ _ => rfl)
  simp [trim,prune,none,keep]

end Ring

namespace Scene
variable {k m : Nat} (S : Scene k m) {g : State m} {A F : Nat → Prop}

theorem unchanged {u v : State (k+1)} (req : S.layout.Requests g A F)
    (no : ∀ b, ¬ A b) (ready : (S.ring g).Ready (fun b => A b ∧ ¬ A b) F u v) :
    S.layout.Hosting g A F A (S.pack g u) (S.pack g v) := by
  have good : ∀ b, A b → (S.ring g).ExtraFirst b := fun b hb => (S.fromA req hb).1
  refine S.transport good (fun _ h => h) (fun e he => (S.fromF req he).1) ?_
  rwa [(S.ring g).trim_empty good no]

theorem final_host (h : ∀ j, j ≤ k+1 → H j) (hg : S.rows S.final)
    (req : S.layout.Requests S.final A F) :
    S.layout.Hosting S.final A F A (S.layout.L S.final) S.layout.goal ∧
    S.layout.Hosting S.final A F A (S.layout.E S.final) S.layout.goal := by
  let P := S.ring S.final
  have good : ∀ b, A b → P.ExtraFirst b := fun b hb => (S.fromA req hb).1
  have live : ∀ e, F e → P.LastExit e := fun e he => (S.fromF req he).1
  have no : ∀ b, ¬ (A b ∧ ¬ A b) := fun _ t => t.2 t.1
  change S.layout.Hosting S.final A F A (S.pack S.final P.l) S.C.right ∧
    S.layout.Hosting S.final A F A (S.pack S.final P.E) S.C.right
  rw [← S.pack_final]
  by_cases someF : ∃ e, F e
  · obtain ⟨e,fe⟩ := someF
    obtain ⟨_,y,hy,f,bad⟩ := S.fromF req fe
    have noA : ∀ b, ¬ A b := fun _ hb => S.final_separate req hb fe
    have nj : ¬ P.StartJump := by
      rintro ⟨t,ht,jump⟩
      exact (S.afterF hg hy f bad ht jump).2.2 rfl
    obtain ⟨p,q⟩ := P.marked_right h S.final_right S.before (S.not_binary hg) nj
    exact ⟨S.unchanged req noA (p.ready no live),S.unchanged req noA (q.ready no live)⟩
  · let W := P.trim A good
    have none : ∀ e, ¬ F e := fun e he => someF ⟨e,he⟩
    obtain ⟨p,q⟩ := W.right_paths h (P.trim_right S.final_right S.before) S.before
    exact ⟨S.transport good (fun _ h => h) live (W.ready_plain p no none),
      S.transport good (fun _ h => h) live (W.ready_plain q no none)⟩

theorem noA_host (h : H k) (clock : FullClock (k+1)) (one : OneClock (k+1))
    (jumpOrder : JumpOrder k) (hg : S.rows g) (reg : S.layout.Regular g)
    (req : S.layout.Requests g A F) (noA : ∀ b, ¬ A b) :
    S.layout.Hosting g A F A (S.layout.L g) (S.layout.E g) := by
  let P := S.ring g
  have no : ∀ b, ¬ (A b ∧ ¬ A b) := fun _ t => t.2 t.1
  apply S.unchanged req noA
  by_cases someF : ∃ e, F e
  · obtain ⟨e,fe⟩ := someF
    obtain ⟨he,y,hy,f,bad⟩ := S.fromF req fe
    have live : ∀ e, F e → P.LastExit e := fun e he => (S.fromF req he).1
    by_cases start : P.StartJump
    · obtain ⟨t,ht,j⟩ := start
      obtain ⟨ends,simple,_⟩ := S.afterF hg hy f bad ht j
      exact (P.marked_start jumpOrder he ends ht j simple).ready no live
    · exact (P.marked_no_start h clock (S.not_binary hg) reg he start).ready no live
  · exact P.ready_plain (P.ordinary h clock one (S.not_binary hg) reg)
      no (fun e he => someF ⟨e,he⟩)

end Scene
end Pivot
