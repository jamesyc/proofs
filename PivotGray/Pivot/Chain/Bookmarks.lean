module
public import Pivot.Chain.NoJump
public import Pivot.Chain.Scene

/-!
# Simultaneous requests at a regular prefix

An artificial edge is oriented. Every such edge in this intermediate
order is backed by a requested A path; an F request is witnessed by
a genuine edge in the indicated clique. The final conversion to a
host listing records all requests in a single order.
-/
@[expose] public section
namespace Pivot
open Detour Defects Line
namespace Ring
variable {k : Nat} (P : Ring k)

def corner (b : Nat) (d : Bool) : State (k+1) := addFirst b (if d then P.R else P.L)

def Aug (A : Nat → Prop) (d : Bool) (x y : State (k+1)) :=
  Flip x y ∨ ∃ b, A b ∧ x = P.corner b d ∧ y = P.corner b (!d)

def Ready (A F : Nat → Prop) (u v : State (k+1)) : Prop :=
  ∃ d : Bool, ∃ t : Tour P.G.Valid (P.Aug A d) u v,
    (∀ b, A b → Across t.order (P.corner b d) (P.corner b (!d))) ∧
    (∀ e, F e → t.Shows (P.K e))

def Aim (d : Bool) : Kind → State (k+1) → State (k+1) → Prop
  | .A b, x, y => x = P.corner b d ∧ y = P.corner b (!d)
  | .F e, x, y => P.K e x ∧ P.K e y ∧ x ≠ y

theorem corner_first (b d) : P.corner b d 0 = b := addFirst_zero _ _

theorem corner_terminal (b d) : P.corner b d (Fin.last k) = P.l (Fin.last k) ∨
    P.corner b d (Fin.last k) = P.c (Fin.last k) := by
  rw [← P.last_succ]
  cases d
  · exact .inl (addFirst_succ _ _ _)
  · exact .inr (addFirst_succ _ _ _)

theorem K_terminal {e x} (h : P.K e x) : x (Fin.last k) = e :=
  (h.2 _ (by have := P.size; simp; omega)).trans (P.ray_last _)

theorem no_corner {e : Nat} (he : P.LastExit e) (b : Nat) (d : Bool) :
    ¬ P.K e (P.corner b d) := by
  intro g
  have h := P.K_terminal g
  have exit := he.2
  rcases P.corner_terminal b d with l | c
  · rw [← h,l,(P.left _).2] at exit
    simp [leftHead,show 0 < k by have := P.size; omega] at exit
  · rw [← h,c,(P.closing _ (by simp)).2] at exit
    contradiction

theorem aim_unique {d : Bool} {u v w : State (k+1)} {i j : Kind}
    (live : ∀ e, i = .F e ∨ j = .F e → P.LastExit e)
    (a : P.Aim d i u v) (b : P.Aim d j u w) : i = j := by
  cases i with
  | A p =>
    cases j with
    | A q =>
      have e := congrFun (a.1.symm.trans b.1) 0
      simp only [corner_first] at e
      exact congrArg Kind.A e
    | F e =>
      exact (P.no_corner (live _ (.inr rfl)) p d (a.1 ▸ b.1)).elim
  | F e =>
    cases j with
    | A q =>
      exact (P.no_corner (live _ (.inl rfl)) q d (b.1 ▸ a.1)).elim
    | F f => exact congrArg Kind.F ((P.K_terminal a.1).symm.trans (P.K_terminal b.1))

variable {P} {A F D M : Nat → Prop} {u v : State (k+1)}

theorem MarkedOrder.ready (h : P.MarkedOrder M u v) (no : ∀ b, ¬ A b)
    (sub : ∀ e, F e → M e) : P.Ready A F u v := by
  obtain ⟨t,seen⟩ := h
  exact ⟨false,t.edges (fun _ _ _ _ edge => .inl edge),
    fun b hb => (no b hb).elim,fun e he => seen e (sub e he)⟩

theorem ready_plain (P : Ring k) (h : Hamilton P.G.Valid Flip u v)
    (no : ∀ b, ¬ A b) (none : ∀ e, ¬ F e) : P.Ready A F u v := by
  obtain ⟨p⟩ := Tour.exists_of h
  exact ⟨false,p.edges (fun _ _ _ _ edge => .inl edge),
    fun b hb => (no b hb).elim,fun e he => (none e he).elim⟩

/-- Concatenate two actual paths by a temporary chord. The marks on
either piece stay in the same order after concatenation. -/
theorem ready_chord (P : Ring k) {b : Nat} {d : Bool} {S T : State (k+1) → Prop}
    (chord : ∀ a, A a ↔ a = b)
    (left : Tour S Flip u (P.corner b d)) (right : Tour T Flip (P.corner b (!d)) v)
    (apart : ∀ z, S z → T z → False) (all : ∀ z, S z ∨ T z ↔ P.G.Valid z)
    (see : ∀ e, F e → left.Shows (P.K e) ∨ right.Shows (P.K e)) :
    P.Ready A F u v := by
  let l := left.edges (Q := P.Aug A d) (fun _ _ _ _ edge => .inl edge)
  let r := right.edges (Q := P.Aug A d) (fun _ _ _ _ edge => .inl edge)
  have m : P.Aug A d (P.corner b d) (P.corner b (!d)) :=
    .inr ⟨b,(chord b).mpr rfl,rfl,rfl⟩
  refine ⟨d,(l.join r apart m).congr all,?_,?_⟩
  · intro a ha
    rw [(chord _).mp ha]
    exact Across.seam l.last r.head
  · intro e he
    rcases see e he with h | h
    · have g : l.Shows (P.K e) := h
      exact (g.before r apart m).congr all
    · have g : r.Shows (P.K e) := h
      exact (g.after l apart m).congr all

theorem Ready.convert (h : P.Ready (fun b => A b ∧ ¬ D b) F u v)
    (live : ∀ e, F e → P.LastExit e) :
    ∃ d, ∃ p q : Subtype (Layout.Need A F D) → State (k+1),
      Route P.G.Valid Flip u v p q ∧
      (∀ i, P.Aim d i.val (p i) (q i)) ∧
      (∀ i j, p i = p j → i = j) := by
  obtain ⟨d,t,C,H⟩ := h
  let I := Subtype (Layout.Need A F D)
  have cuts : ∀ i : I, ∃ e : State (k+1) × State (k+1),
      Across t.order e.1 e.2 ∧ P.Aim d i.val e.1 e.2 := by
    rintro ⟨b | e,req⟩
    · exact ⟨(P.corner b d,P.corner b (!d)),C _ req,rfl,rfl⟩
    · obtain ⟨x,y,a,hx,hy⟩ := H e req
      exact ⟨(x,y),a,hx,hy,a.ne t.nd⟩
  let p := fun i : I => (Classical.choose (cuts i)).1
  let q := fun i : I => (Classical.choose (cuts i)).2
  have seen : ∀ i : I, Across t.order (p i) (q i) ∧ P.Aim d i.val (p i) (q i) :=
    fun i => Classical.choose_spec (cuts i)
  refine ⟨d,p,q,⟨t.order,t.nd,t.mem,?_,t.head,t.last,fun i => (seen i).1⟩,
    fun i => (seen i).2,?_⟩
  · apply t.steps.monoOn
    rintro x _ y _ (e | ⟨b,hb,rfl,rfl⟩)
    · exact .inl e
    · let i : I := ⟨.A b,hb⟩
      exact .inr ⟨i,(seen i).2.1,(seen i).2.2⟩
  · intro i j he
    apply Subtype.ext
    refine P.aim_unique (w := q j) ?_ (seen i).2 ?_
    · rintro e (a | a)
      · apply live
        have r := i.property
        rw [a] at r
        exact r
      · apply live
        have r := j.property
        rw [a] at r
        exact r
    · rw [he]
      exact (seen j).2

end Ring

namespace Scene
variable {k m : Nat} (S : Scene k m) {g : State m}
  {A F D : Nat → Prop} {u v : State (k+1)}

theorem transport (good : ∀ b, D b → (S.ring g).ExtraFirst b)
    (sub : ∀ b, D b → A b) (live : ∀ e, F e → (S.ring g).LastExit e)
    (ready : ((S.ring g).trim D good).Ready (fun b => A b ∧ ¬ D b) F u v) :
    S.layout.Hosting g A F D (S.pack g u) (S.pack g v) := by
  let P := S.ring g
  let W := P.trim D good
  have fw : ∀ e, F e → W.LastExit e :=
    fun e he => (P.trim_last _).mpr (live e he)
  obtain ⟨d,p,q,route,mark,sep⟩ := ready.convert fw
  have body : ∀ z, S.layout.Body g A D z ↔ ∃ x, W.G.Valid x ∧ S.pack g x = z := by
    intro z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,none⟩
      refine ⟨x,(P.trim_valid _).mpr ⟨hx,fun dx => ?_⟩,rfl⟩
      exact none ⟨x 0,sub _ dx,dx,x,⟨hx,rfl⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨v,no⟩ := (P.trim_valid _).mp hx
      refine ⟨⟨x,v,rfl⟩,?_⟩
      rintro ⟨b,_,db,z,hz,e⟩
      have same := (S.D.paste_inj e).1
      subst z
      exact no (hz.2.symm ▸ db)
  refine ⟨_,_,route.map (S.pack g) (fun _ _ _ _ eq => (S.D.paste_inj eq).1)
    (fun _ _ _ _ f => S.pack_flip _ f) body,?_,
    fun i j e _ => sep i j (S.D.paste_inj e).1⟩
  intro i
  have m := mark i
  cases h : i.val with
  | A b =>
    rw [h] at m
    change (_ ∧ _) ∨ (_ ∧ _)
    change p i = W.corner b d ∧ q i = W.corner b (!d) at m
    simp only [Function.comp_apply,m.1,m.2]
    cases d
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  | F e =>
    rw [h] at m
    have incl : ∀ z, W.K e z → P.K e z :=
      fun z hz => ⟨((P.trim_valid _).mp hz.1).1,hz.2⟩
    exact ⟨⟨p i,incl _ m.1,rfl⟩,⟨q i,incl _ m.2.1,rfl⟩,
      fun eq => m.2.2 ((S.D.paste_inj eq).1)⟩

end Scene
end Pivot
