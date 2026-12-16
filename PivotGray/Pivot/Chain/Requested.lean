module
public import Pivot.Chain.Regular

/-!
# Hosts of requested A sheets

First donate every requested sheet. If this creates a defective
listing, restore exactly one of the requested letters and use its
temporary chord. The base of the ring is unchanged by these
deletions, even at the level of labels.
-/
@[expose] public section
namespace Pivot
open Line Defects

namespace Ring
variable {k : Nat} (P : Ring k) {A F D : Nat → Prop}

def Admission (A F : Nat → Prop) : Prop :=
  ∃ D, ∃ good : ∀ b, D b → P.ExtraFirst b, (∀ b, D b → A b) ∧
    (P.trim D good).Ready (fun b => A b ∧ ¬ D b) F P.l P.E

theorem exit_extra {i : Fin (k+1)} {e : Nat} (pos : 0 < i.val) (he : Exit P.G i e) :
    e ≠ P.l i ∧ e ≠ P.c i := by
  have ex := he.2
  constructor
  · intro eq
    rw [eq,(P.left _).2] at ex
    simp [leftHead,pos] at ex
  · intro eq
    rw [eq] at ex
    by_cases lt : i.val < k
    · rw [(P.forward _ (by omega)).2] at ex
      simp [rightHead,lt] at ex
    · rw [(P.closing _ (by omega)).2] at ex
      contradiction

theorem trim_bare {good : ∀ b, D b → P.ExtraFirst b} :
    (P.trim D good).base.Bare ↔ P.base.Bare := by
  constructor
  · intro h i a ma
    exact h i a ((P.trim_mem (good := good) i.succ a).mpr ⟨ma,fun e => (Fin.succ_ne_zero i e).elim⟩)
  · intro h i a ma
    exact h i a ((P.trim_mem (good := good) i.succ a).mp ma).1

theorem trim_only {good : ∀ b, D b → P.ExtraFirst b} (only : onlyFirst P.G) :
    onlyFirst (P.trim D good).G :=
  fun i a ex => only i a ((P.trim_exit i a).mp ex).1

theorem trim_pure {good : ∀ b, D b → P.ExtraFirst b} (p : P.Pure) :
    (P.trim D good).Pure :=
  fun i hi a ma => p i hi a ((P.trim_mem i a).mp ma).1

theorem trim_internal {good : ∀ b, D b → P.ExtraFirst b} :
    InternalExit (P.trim D good).G ↔ InternalExit P.G := by
  constructor
  · rintro ⟨i,p,t,a,m⟩
    exact ⟨i,p,t,a,((P.trim_exit _ _).mp m).1⟩
  · rintro ⟨i,p,t,a,m⟩
    exact ⟨i,p,t,a,(P.trim_exit _ _).mpr ⟨m,fun eq => by subst i; contradiction⟩⟩

theorem trim_jump {good : ∀ b, D b → P.ExtraFirst b} :
    HasJump (P.trim D good).G ↔ HasJump P.G := by
  constructor
  · rintro ⟨i,t,lt,a,ma,h⟩
    exact ⟨i,t,lt,a,((P.trim_mem _ _).mp ma).1,h⟩
  · rintro ⟨i,t,lt,a,ma,h⟩
    refine ⟨i,t,lt,a,(P.trim_mem _ _).mpr ⟨ma,?_⟩,h⟩
    intro eq d
    subst i
    have := (good _ d).2.2
    rw [h] at this
    contradiction

theorem trim_extra {good : ∀ b, D b → P.ExtraFirst b} {b : Nat} :
    (P.trim D good).ExtraFirst b ↔ P.ExtraFirst b ∧ ¬ D b := by
  simp only [ExtraFirst,P.trim_exit]
  simp [a,trim,prune,and_assoc]

theorem donate_plain (good : ∀ b, A b → P.ExtraFirst b) (none : ∀ e, ¬ F e)
    (h : Hamilton (P.trim A good).G.Valid Flip P.l P.E) : P.Admission A F :=
  ⟨A,good,fun _ h => h,(P.trim A good).ready_plain h (fun _ h => h.2 h.1) none⟩

theorem donate_marked (good : ∀ b, A b → P.ExtraFirst b)
    (live : ∀ e, F e → P.LastExit e)
    (h : (P.trim A good).MarkedOrder (P.trim A good).LastExit P.l P.E) :
    P.Admission A F :=
  ⟨A,good,fun _ h => h,h.ready (fun _ h => h.2 h.1) (fun e he => (P.trim_last _).mpr (live e he))⟩

theorem retain_one {b : Nat} (hb : A b) (good : ∀ d, A d → P.ExtraFirst d)
    (work : ∀ D, ∀ gd : ∀ d, D d → P.ExtraFirst d,
      (∀ d, D d → A d) → (∀ d, A d ∧ ¬ D d ↔ d = b) → (P.trim D gd).ExtraFirst b →
      (∀ d, Exit (P.trim D gd).G 0 d → d = b ∨ Exit (P.trim A good).G 0 d) →
      (P.trim D gd).Ready (fun d => A d ∧ ¬ D d) F P.l P.E) : P.Admission A F := by
  let K := fun d => A d ∧ d ≠ b
  have gd : ∀ d, K d → P.ExtraFirst d := fun d h => good d h.1
  refine ⟨K,gd,fun _ h => h.1,work K gd (fun _ h => h.1) ?_ ((P.trim_extra).mpr ⟨good _ hb,
    fun h => h.2 rfl⟩) ?_⟩
  · intro d
    constructor
    · rintro ⟨ad,n⟩
      exact Classical.byContradiction fun ne => n ⟨ad,ne⟩
    · rintro rfl
      exact ⟨hb,fun h => h.2 rfl⟩
  · intro d hd
    by_cases eq : d = b
    · exact .inl eq
    obtain ⟨ex,m⟩ := (P.trim_exit _ _).mp hd
    exact .inr ((P.trim_exit _ _).mpr ⟨ex,fun _ ad => m rfl ⟨ad,eq⟩⟩)

theorem ask_only (h : H k) {b : Nat} (hb : A b)
    (good : ∀ d, A d → P.ExtraFirst d) (none : ∀ e, ¬ F e)
    (only : onlyFirst P.G) : P.Admission A F := by
  let W := P.trim A good
  by_cases exceptional : ∃ d, W.TypeA d
  · obtain ⟨d,bad⟩ := exceptional
    obtain ⟨hd,nd⟩ := (P.trim_extra).mp bad.extra
    have bd : b ≠ d := fun eq => nd (eq ▸ hb)
    apply P.retain_one hb good
    intro D gd sub chord wb two
    let T := P.trim D gd
    have wd : T.ExtraFirst d := P.trim_extra.mpr ⟨hd,fun dd => nd (sub _ dd)⟩
    refine T.bare_chord wb wd bd ?_ (P.trim_only only)
      (P.trim_bare.mpr (P.trim_bare.mp bad.bare)) bad.odd chord none
    intro i hi
    rcases two i hi with eq | ex
    · exact .inr (.inl eq)
    · exact (bad.two i ex).imp_right Or.inr
  · exact P.donate_plain good none
      (W.only_first h (P.trim_only only) (fun i bad => exceptional ⟨i,bad⟩))

/-- At an internal exit the only missing ingredient is the one-ended
clockwise lemma. If a jump remains, it is at the first vertex, and
its label is a third usable choice. -/
theorem ask_internal (one : OneClock (k+1)) (good : ∀ d, A d → P.ExtraFirst d)
    (none : ∀ e, ¬ F e) (no : ∀ e, ¬ P.LastExit e) (pure : P.Pure)
    (outside : InternalExit P.G) : P.Admission A F := by
  let W := P.trim A good
  apply P.donate_plain good none
  apply W.clock_one one (P.trim_internal.mpr outside) (fun e he => no e ((P.trim_last e).mp he))
  by_cases jump : HasJump W.G
  · exact .inl (W.wide_jump (W.pure_start (P.trim_pure pure) jump))
  · exact .inr jump

theorem ask_terminal (h : H k) {b e : Nat} (hb : A b)
    (good : ∀ d, A d → P.ExtraFirst d) (live : ∀ f, F f → P.LastExit f)
    (he : P.LastExit e) (pure : P.Pure) (ni : ¬ InternalExit P.G) (nj : ¬ HasJump P.G) :
    P.Admission A F := by
  let W := P.trim A good
  by_cases two : ∃ d, W.ExtraFirst d
  · obtain ⟨d,hd⟩ := two
    exact P.donate_marked good live (W.no_jump h (fun j => nj (P.trim_jump.mp j))
      (fun i => ni (P.trim_internal.mp i)) (W.wide_extra hd) ((P.trim_last e).mpr he)
      (fun bad => hd.1 (bad.single d hd.2)))
  apply P.retain_one hb good
  intro D gd _ chord wb either
  let T := P.trim D gd
  refine T.green_chord h (fun j => nj (P.trim_jump.mp j)) (fun i => ni (P.trim_internal.mp i))
    (T.pure_single (P.trim_pure pure)) (T.wide_extra wb) ((P.trim_last e).mpr he) wb
    ?_ chord (fun f hf => (P.trim_last f).mpr (live f hf))
  intro i hi
  rcases either i hi with eq | m
  · exact .inr eq
  · exact .inl (Classical.byContradiction (fun ne => two ⟨i,ne,m⟩))

end Ring

namespace Scene
variable {k m : Nat} (S : Scene k m) {g y : State m} {A F : Nat → Prop}

/-- A new exit away from the first position used to be a loop.
Consequently all such exits are at the same position. -/
theorem afterA_last (hg : S.rows g) (hy : S.rows y) (f : Flip y g)
    {b e : Nat} (bad : (S.ring y).TypeA b) (he : (S.ring g).LastExit e) :
    ¬ InternalExit (S.ring g).G := by
  obtain ⟨j,change⟩ := S.C.net.changed_heads S.D hy hg f
  have old : ∀ i : Fin (k+1), 0 < i.val → ∀ a, Exit (S.ring g).G i a →
      S.C.net.dest S.D y j = some i := by
    intro i hi a ha
    obtain ⟨l,c⟩ := (S.ring g).exit_extra hi ha
    have loop := (((S.ring y).base_loops bad.bare i hi a ha.1).resolve_left l).resolve_left c
    rcases change i a with eq | q
    · have := loop.symm.trans (eq.trans ha.2)
      contradiction
    · exact q.1.symm.trans loop
  have hk := S.hk
  rintro ⟨i,p,t,a,ha⟩
  have same := Option.some.inj ((old i p a ha).symm.trans (old _ (by simp; omega) e he))
  subst i
  simp at t

theorem A_host (h : H k) (clock : FullClock (k+1)) (one : OneClock (k+1))
    (hg : S.rows g) (req : S.layout.Requests g A F) {b : Nat} (hb : A b) :
    ∃ D, S.layout.Hosting g A F D (S.layout.L g) (S.layout.E g) := by
  let P := S.ring g
  have good : ∀ d, A d → P.ExtraFirst d := fun d hd => (S.fromA req hd).1
  have live : ∀ e, F e → P.LastExit e := fun e he => (S.fromF req he).1
  obtain ⟨ab,y,hy,f,bad⟩ := S.fromA req hb
  suffices P.Admission A F by
    obtain ⟨D,gd,sub,t⟩ := this
    exact ⟨D,S.transport gd sub live t⟩
  by_cases term : ∃ e, P.LastExit e
  · obtain ⟨e,he⟩ := term
    have hk := S.hk
    have pure : P.Pure := S.afterA hg hy f bad (by
      intro only
      have eq := only _ _ he
      simp only [Fin.val_last] at eq
      omega)
    have ni := S.afterA_last hg hy f bad he
    by_cases jump : HasJump P.G
    · obtain ⟨t,ht,j⟩ := P.pure_start pure jump
      have none : ∀ u, ¬ F u := by
        intro u hu
        obtain ⟨_,x,hx,fx,bf⟩ := S.fromF req hu
        have ends := (S.afterF hg hx fx bf ht j).1
        exact ab.1 (P.ends_single ends _ ab.2)
      let W := P.trim A good
      exact P.donate_plain good none
        (W.clock_both clock ((P.trim_last e).mpr he) (.inr (P.trim_jump.mpr jump)))
    · exact P.ask_terminal h hb good live he pure ni jump
  · have no : ∀ e, ¬ P.LastExit e := fun e he => term ⟨e,he⟩
    have none : ∀ e, ¬ F e := fun e he => no _ (live e he)
    rcases P.only_or_internal no with only | ex
    · exact P.ask_only h hb good none only
    · have pure : P.Pure := S.afterA hg hy f bad (by
        intro only
        obtain ⟨i,hi,_,d,hd⟩ := ex
        exact (Nat.ne_of_gt hi) (only i d hd))
      exact P.ask_internal one good none no pure ex

end Scene
end Pivot
