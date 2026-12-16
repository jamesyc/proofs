module
public import Pivot.Chain.Expansion

/-!
# Simultaneous collapse of forward labels

All chosen parallel copies of right steps can be suppressed in one
operation. The fibre of each reduced word is a product of cliques.
The all-left word has a singleton fibre. Cutting off the final
fibre therefore leaves a path from left that can enter the final
box at **any** prescribed representative.
-/
@[expose] public section
namespace Pivot
open Line

theorem box_path {n : Nat} (X : Fin n → List Nat) (P : Fin n → Nat → Prop) (u : State n)
    (hu : ∀ i, u i ∈ X i ∧ P i (u i)) :
    ∃ v, Hamilton (fun y : State n => ∀ i, y i ∈ X i ∧ P i (y i)) Flip u v := by
  induction n with
  | zero =>
    exact ⟨u,(Hamilton.singleton u Flip).congr (fun x =>
      ⟨fun _ i => Fin.elim0 i,fun _ => funext fun i => Fin.elim0 i⟩)⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih (X ∘ Fin.succ) (P ∘ Fin.succ) (u ∘ Fin.succ) (fun i => hu i.succ)
    obtain ⟨xs,_,mem⟩ := nodupSelect (X 0) (P 0)
    obtain ⟨b,_,g⟩ := h.strip_from xs ((mem _).mpr (hu 0))
    let f : State n × Nat → State (n+1) := fun p => addFirst p.2 p.1
    have step : ∀ p q, StripAdj Flip p q → Flip (f p) (f q) := by
      rintro ⟨x,a⟩ ⟨y,b⟩ (⟨e,h⟩ | ⟨h,e⟩)
      · change a = b at h
        subst b; exact rest_flip _ e
      · change x = y at h
        subst y; exact first_flip _ e
    refine ⟨f (v,b),?_⟩
    have ini : f (u ∘ Fin.succ,u 0) = u := addFirst_eta _
    exact ini ▸ (show Hamilton (fun y : State (n+1) => ∀ i, y i ∈ X i ∧ P i (y i)) Flip
      (f (u ∘ Fin.succ,u 0)) (f (v,b)) from by
      apply g.map f
      · rintro ⟨x,a⟩ _ ⟨y,b⟩ _ eq
        exact Prod.ext (addFirst_inj eq).2 (addFirst_inj eq).1
      · exact fun p _ q _ => step p q
      · intro z
        constructor
        · intro hz
          exact ⟨(z ∘ Fin.succ,z 0),⟨fun i => hz i.succ,(mem _).mpr (hz 0)⟩,addFirst_eta z⟩
        · rintro ⟨⟨x,a⟩,⟨hx,ha⟩,rfl⟩ i
          cases i using Fin.cases with
          | zero => exact (mem _).mp ha
          | succ i => exact hx i)

namespace Chain
variable {n : Nat} {C : Chain n}

/-- A choice of parallel labels to identify with each right step. -/
structure Box (C : Chain n) where
  good : Fin n → Nat → Prop
  yes : ∀ i, good i (C.right i)
  no : ∀ i, ¬ good i (C.left i)
  head : ∀ i a, a ∈ C.labels i → good i a → C.head i a = rightHead i

namespace Box
variable (B : Box C)

noncomputable def clean (i : Fin n) (a : Nat) : Nat := by
  classical
  exact if B.good i a then C.right i else a

noncomputable def norm (x : State n) (i : Fin n) := B.clean i (x i)

theorem clean_good {i a} (h : B.good i a) : B.clean i a = C.right i := by
  classical
  simp [clean,h]

theorem clean_bad {i a} (h : ¬ B.good i a) : B.clean i a = a := by
  classical
  simp [clean,h]

@[simp] theorem clean_right (i) : B.clean i (C.right i) = C.right i := B.clean_good (B.yes i)
@[simp] theorem clean_left (i) : B.clean i (C.left i) = C.left i := B.clean_bad (B.no i)

theorem clean_eq_right {i a} : B.clean i a = C.right i ↔ B.good i a := by
  refine ⟨?_,B.clean_good⟩
  intro h
  by_cases ha : B.good i a
  · exact ha
  · rw [B.clean_bad ha] at h
    exact h.symm ▸ B.yes i

theorem clean_mem {i a} (h : a ∈ C.labels i) : B.clean i a ∈ C.labels i := by
  by_cases g : B.good i a
  · rw [B.clean_good g]; exact C.right_mem _
  · rwa [B.clean_bad g]

theorem clean_head {i a} (h : a ∈ C.labels i) :
    C.head i (B.clean i a) = C.head i a := by
  by_cases g : B.good i a
  · rw [B.clean_good g,C.head_right,B.head i a h g]
  · rw [B.clean_bad g]

@[simp] theorem clean_clean (i a) : B.clean i (B.clean i a) = B.clean i a := by
  by_cases g : B.good i a
  · rw [B.clean_good g,B.clean_right]
  · rw [B.clean_bad g,B.clean_bad g]

noncomputable def reduced : Chain n := by
  classical
  exact {
    C with
    labels := fun i => (C.labels i).filter (fun a => decide (B.clean i a = a))
    left_mem := fun i => by simp [C.left_mem]
    right_mem := fun i => by simp [C.right_mem] }

@[simp] theorem reduced_mem (i a) :
    a ∈ B.reduced.labels i ↔ a ∈ C.labels i ∧ B.clean i a = a := by
  classical
  simp [reduced]

def fibre (x y : State n) : Prop := ∀ i, y i ∈ C.labels i ∧ B.clean i (y i) = x i

theorem norm_fibre {y} (h : C.Valid y) : B.fibre (B.norm y) y :=
  fun i => ⟨h.1 i,rfl⟩

theorem self_fibre {x} (hx : B.reduced.Valid x) : B.fibre x x :=
  fun i => (B.reduced_mem _ _).mp (hx.1 i)

theorem same_parent {x y} (hy : B.fibre x y) : C.parent x = C.parent y := by
  funext i
  simp only [parent,← (hy i).2,B.clean_head (hy i).1]

theorem unique {x z y} (h : B.fibre x y) (g : B.fibre z y) : x = z :=
  funext fun i => (h i).2.symm.trans (g i).2

theorem project {y} (hy : C.Valid y) : B.reduced.Valid (B.norm y) := by
  refine ⟨fun i => (B.reduced_mem _ _).mpr ⟨B.clean_mem (hy.1 i),B.clean_clean _ _⟩,?_⟩
  change ∀ j, Escapes (C.parent (B.norm y)) j
  rw [B.same_parent (B.norm_fibre hy)]
  exact hy.2

theorem lift_valid {x y} (hx : B.reduced.Valid x) (hy : B.fibre x y) : C.Valid y := by
  refine ⟨fun i => (hy i).1,?_⟩
  rw [← B.same_parent hy]
  exact hx.2

theorem expansion : Fibre.Expansion B.reduced.Valid Flip B.fibre Flip := by
  constructor
  · exact fun _ _ _ _ _ h g => B.unique h g
  · intro x hx p hp
    obtain ⟨u,hu⟩ := box_path C.labels (fun i a => B.clean i a = x i) p hp
    exact ⟨u,hu.ends.2,hu⟩
  · rintro x hx z hz ⟨i,ne,eq⟩ p hp
    have f : B.fibre z (set p i (z i)) := by
      intro j
      by_cases e : j = i
      · subst j
        rw [set_self]
        exact B.self_fibre hz i
      · rw [set_other _ e,← eq j e]
        exact hp j
    refine ⟨_,f,i,?_,fun j hj => (set_other p hj _).symm⟩
    rw [set_self]
    intro ex
    exact ne ((hp i).2.symm.trans ((congrArg (B.clean i) ex).trans (B.self_fibre hz i).2))

theorem left_single {x} (h : B.fibre C.left x) : x = C.left := by
  funext i
  have hi := (h i).2
  by_cases g : B.good i (x i)
  · rw [B.clean_good g] at hi
    exact (C.diff i hi.symm).elim
  · rwa [B.clean_bad g] at hi

theorem rest (h : H n) (hne : 0 < n) {u : State n} (hu : B.fibre C.right u) :
    ∃ w, Hamilton (fun x => C.Valid x ∧ ¬ B.fibre C.right x) Flip C.left w ∧ Flip w u := by
  have all : Hamilton B.reduced.Valid Flip C.right C.left := (h B.reduced).rev Flip.symm
  have distinct : C.right ≠ C.left := fun e => C.diff ⟨0,hne⟩ (congrFun e.symm _)
  obtain ⟨z,step,tail⟩ := all.uncons distinct
  have E := B.expansion
  obtain ⟨v,hv,uv⟩ := E.next _ all.ends.1 _ tail.ends.1.1 step u hu
  obtain ⟨w,hw,hp⟩ := (E.sub (T := fun x => B.reduced.Valid x ∧ x ≠ C.right)
    (fun _ s => s.1)).lift tail hv
  rw [B.left_single hw] at hp
  refine ⟨v,(hp.rev Flip.symm).congr ?_,uv.symm⟩
  intro x
  constructor
  · rintro ⟨t,⟨ht,ne⟩,tx⟩
    exact ⟨B.lift_valid ht tx,fun r => ne (B.unique tx r)⟩
  · rintro ⟨hx,nx⟩
    exact ⟨_,⟨B.project hx,fun e => nx (e ▸ B.norm_fibre hx)⟩,B.norm_fibre hx⟩

theorem finish_valid {u : State n} (hu : B.fibre C.right u) : C.Valid u :=
  B.lift_valid B.reduced.valid_right hu

theorem finish {u : State n} :
    B.fibre C.right u ↔ ∀ i, u i ∈ C.labels i ∧ B.good i (u i) := by
  unfold fibre
  simp only [B.clean_eq_right]

end Box
end Chain

namespace Ring
variable {k : Nat} (P : Ring k)

/-- Immediate right steps can have arbitrary multiplicity. At the last
position include the literal closing label and every genuine exit. -/
def Lane (i : Fin k) (a : Nat) : Prop :=
  if i = P.last then a = P.c (Fin.last k) ∨ P.LastExit a
  else P.G.head i.succ a = rightHead i.succ

theorem lane_last (a) : P.Lane P.last a ↔ a = P.c (Fin.last k) ∨ P.LastExit a := by
  simp [Lane]

theorem lane_before {i} (h : i ≠ P.last) (a) :
    P.Lane i a ↔ P.G.head i.succ a = rightHead i.succ := by simp [Lane,h]

theorem before_last {i : Fin k} (h : i ≠ P.last) : i.val+1 < k := by
  have eq : P.last.val + 1 = k := lastPos_spec (n := k) (by have := P.size; omega)
  omega

def box : Chain.Box P.base where
  good := P.Lane
  yes i := by
    by_cases e : i = P.last
    · subst i
      apply (P.lane_last _).mpr
      left
      change P.c P.last.succ = _
      rw [P.last_succ]
    · exact (P.lane_before e _).mpr (P.forward i.succ
        (by have := P.before_last e; simp; omega)).2
  no i := by
    by_cases e : i = P.last
    · subst i
      rw [P.lane_last]
      change ¬ (P.l P.last.succ = _ ∨ P.LastExit (P.l P.last.succ))
      rw [P.last_succ]
      intro g
      rcases g with h | h
      · exact P.diff _ h
      · have head := h.2
        have hk := P.size
        rw [(P.left _).2] at head
        simp [leftHead,show 0 < k by omega] at head
    · rw [P.lane_before e]
      intro head
      change P.G.head _ (P.l i.succ) = _ at head
      rw [(P.left _).2] at head
      exact left_right_ne (by have := P.size; omega) head
  head i a _ g := by
    by_cases e : i = P.last
    · subst i
      rcases (P.lane_last _).mp g with h | h
      · have eq : a = P.base.right P.last := by
          change a = P.c P.last.succ
          rw [P.last_succ,h]
        rw [eq,P.base.head_right]
      · exact (P.terminal_copy h).2.2.2.symm.trans (P.base.head_right _)
    · have f := (P.lane_before e _).mp g
      have eq := (P.forward i.succ (by have := P.before_last e; simp; omega)).2
      change (removeFirst k).outside (P.G.head i.succ a) = _
      rw [f,← eq]
      exact (P.B_right i).2

def FinalBox := P.box.fibre P.R
def Green (x : State k) := P.FinalBox x ∧ P.LastExit (x P.last)
def Blue (x : State k) := P.FinalBox x ∧ x P.last = P.c (Fin.last k)
def Rest (x : State k) := P.B.Valid x ∧ ¬ P.FinalBox x

theorem final_iff {x : State k} :
    P.FinalBox x ↔ ∀ i, x i ∈ P.B.labels i ∧ P.Lane i (x i) := P.box.finish

theorem final_valid {x : State k} (hx : P.FinalBox x) : P.B.Valid x :=
  P.box.finish_valid hx

theorem right_blue : P.Blue P.R := by
  refine ⟨P.box.self_fibre P.box.reduced.valid_right,?_⟩
  simp only [R,Function.comp_apply,P.last_succ]

theorem blue_not_green {x} (b : P.Blue x) (g : P.Green x) : False := by
  have eq := g.2.2
  rw [b.2,(P.closing _ (by simp)).2] at eq
  contradiction

theorem final_partition {x} : P.FinalBox x ↔ P.Green x ∨ P.Blue x := by
  constructor
  · intro h
    rcases (P.lane_last _).mp ((P.final_iff.mp h) P.last).2 with b | g
    · exact .inr ⟨h,b⟩
    · exact .inl ⟨h,g⟩
  · exact fun h => h.elim And.left And.left

theorem valid_parts {x} : P.B.Valid x ↔ P.Rest x ∨ P.Green x ∨ P.Blue x := by
  rw [← P.final_partition]
  exact ⟨fun h => by
      by_cases g : P.FinalBox x
      · exact .inr g
      · exact .inl ⟨h,g⟩,
    fun h => h.elim And.left P.final_valid⟩

theorem ray_green {e} (he : P.LastExit e) : P.Green (P.rayTail e) := by
  rw [P.rayTail_eq]
  constructor
  · apply P.final_iff.mpr
    intro i
    by_cases h : i = P.last
    · subst i
      rw [Chain.set_self]
      exact ⟨(P.terminal_copy he).1,(P.lane_last _).mpr (.inr he)⟩
    · rw [Chain.set_other _ h]
      exact P.final_iff.mp P.right_blue.1 i
  · rw [Chain.set_self]; exact he

theorem lane_path (T : Nat → Prop) {x : State k} (fx : P.FinalBox x) (tx : T (x P.last)) :
    ∃ y, Hamilton (fun z => P.FinalBox z ∧ T (z P.last)) Flip x y := by
  let pred := fun i a => P.Lane i a ∧ (i = P.last → T a)
  obtain ⟨y,h⟩ := box_path P.B.labels pred x (by
    intro i
    have hi := P.final_iff.mp fx i
    exact ⟨hi.1,hi.2,by intro e; subst i; exact tx⟩)
  refine ⟨y,h.congr ?_⟩
  intro z
  constructor
  · intro f
    exact ⟨P.final_iff.mpr (fun i => ⟨(f i).1,(f i).2.1⟩),(f _).2.2 rfl⟩
  · rintro ⟨f,g⟩ i
    have hi := P.final_iff.mp f i
    exact ⟨hi.1,hi.2,by intro e; subst i; exact g⟩

/-- Order the last box with all green rows consecutive, followed by
the closing face, and choose the matching entry from the preceding
part only after the box ordering is fixed. -/
theorem three_parts (h : H k) {e : Nat} (he : P.LastExit e) :
    ∃ w x y z, Hamilton P.Rest Flip P.L w ∧ Flip w x ∧
      Hamilton P.Green Flip x y ∧ Flip y z ∧ Hamilton P.Blue Flip z P.R := by
  obtain ⟨z,b⟩ := P.lane_path (fun a => a = P.c (Fin.last k)) P.right_blue.1 P.right_blue.2
  have bz : P.Blue z := b.ends.2
  let y := Chain.set z P.last e
  have gy : P.Green y := by
    refine ⟨P.final_iff.mpr ?_,by rw [show y P.last = e from Chain.set_self _ _ _]; exact he⟩
    intro i
    by_cases hi : i = P.last
    · subst i
      rw [show y P.last = e from Chain.set_self _ _ _]
      exact ⟨(P.terminal_copy he).1,(P.lane_last _).mpr (.inr he)⟩
    · rw [show y i = z i from Chain.set_other _ hi _]
      exact P.final_iff.mp bz.1 i
  have yz : Flip y z := ⟨P.last,by
    intro eq
    have ey := gy.2
    rw [eq] at ey
    exact P.blue_not_green bz ⟨bz.1,ey⟩,fun j hj => Chain.set_other _ hj _⟩
  obtain ⟨x,g⟩ := P.lane_path P.LastExit gy.1 gy.2
  obtain ⟨w,r,wx⟩ := P.box.rest h (by have := P.size; omega) g.ends.2.1
  exact ⟨w,x,y,z,r,wx,g.rev Flip.symm,yz,b.rev Flip.symm⟩

theorem green_head {x : State k} (gx : P.Green x) {i : Fin k} (h : i ≠ P.last) :
    P.G.head i.succ (x i) = rightHead i.succ :=
  (P.lane_before h _).mp (P.final_iff.mp gx.1 i).2

/-- Above a green position the entire first clique is available,
not just the copies of the left exit. -/
theorem green_valid {x : State k} (gx : P.Green x) {a : Nat} (ha : P.Usable a) :
    P.G.Valid (addFirst a x) := by
  have ray := P.ray_valid gx.2 ha
  have same : P.G.parent (addFirst a x) =
      P.G.parent (addFirst a (P.rayTail (x P.last))) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Net.parent,addFirst_succ]
      by_cases e : j = P.last
      · subst j
        rw [P.rayTail_eq,Chain.set_self]
      · rw [P.green_head gx e,P.green_head (P.ray_green gx.2) e]
  refine ⟨?_,by rw [same]; exact ray.2⟩
  intro i
  cases i using Fin.cases with
  | zero => exact ha.1
  | succ j => exact (P.final_iff.mp gx.1 j).1

theorem green_forced (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    {a : Nat} {x : State k} (hx : P.G.Valid (addFirst a x)) (ha : ¬ Exit P.G 0 a) :
    P.Green x := by
  let y := addFirst a x
  have no : ∀ i : Fin (k+1), i.val < k → ¬ Exit P.G i (y i) := by
    intro i hi ex
    by_cases z : i.val = 0
    · have eq : i = 0 := Fin.ext z
      subst i; exact ha ex
    · exact ni ⟨i,by omega,by omega,_,ex⟩
  have ex : P.LastExit (x P.last) := by
    apply Classical.byContradiction
    intro noEnd
    have q := P.exit_or_step nj hx (Fin.last k) (by
      intro j _
      by_cases h : j = Fin.last k
      · subst j
        have l : addFirst a x (Fin.last k) = x P.last := by rw [← P.last_succ,addFirst_succ]
        rw [l]; exact noEnd
      · have : (Fin.last k).val = k := rfl
        exact no _ (by omega))
    simpa using q.1
  refine ⟨P.final_iff.mpr ?_,ex⟩
  intro i
  refine ⟨hx.1 i.succ,?_⟩
  by_cases h : i = P.last
  · subst i
    exact (P.lane_last _).mpr (.inr ex)
  · have hi := P.before_last h
    exact (P.lane_before h _).mpr (P.exit_or_step nj hx i.succ
      (fun j le => no j (by simp only [Fin.val_succ] at le; omega))).2

theorem legal_labels (nj : ¬ HasJump P.G) (ni : ¬ InternalExit P.G)
    (a : Nat) (x : State k) :
    P.G.Valid (addFirst a x) ↔
      (P.Green x ∧ P.Usable a) ∨
      ((P.Rest x ∨ P.Blue x) ∧ Exit P.G 0 a) := by
  constructor
  · intro v
    have bx : P.B.Valid x := ((first_head_eq P.G x).mp v).1
    by_cases g : P.Green x
    · exact .inl ⟨g,v.1 0,cannot_loop _ v 0⟩
    · have na : Exit P.G 0 a :=
        Classical.byContradiction (fun n => g (P.green_forced nj ni v n))
      exact .inr ⟨(P.valid_parts.mp bx).imp_right (fun p => p.resolve_left g),na⟩
  · rintro (⟨g,a⟩ | ⟨x,a⟩)
    · exact P.green_valid g a
    · exact (first_valid _ a _).mpr (x.elim And.left (fun b => P.final_valid b.1))

def SingleSteps : Prop := ∀ i : Fin (k+1), 0 < i.val → i.val < k →
    ∀ b ∈ P.G.labels i, P.G.head i b = rightHead i → b = P.c i

theorem green_single {u : State k} (unique : ∀ x, P.Green x → x = u) {e : Nat}
    (he : P.LastExit e) :
    (∀ d, P.LastExit d → d = e) ∧ P.SingleSteps := by
  have ray := P.ray_green he
  have eq : ∀ x, P.Green x → x = P.rayTail e :=
    fun x hx => (unique _ hx).trans (unique _ ray).symm
  constructor
  · intro d hd
    have h := congrFun (eq _ (P.ray_green hd)) P.last
    simpa [P.rayTail_eq] using h
  · intro i pos lt b mb hb
    cases i using Fin.cases with
    | zero => contradiction
    | succ j =>
      have hj : j ≠ P.last := by
        intro h; subst j
        rw [P.last_succ] at lt
        simp at lt
      let z := Chain.set (P.rayTail e) j b
      have zg : P.Green z := by
        constructor
        · apply P.final_iff.mpr
          intro i
          by_cases h : i = j
          · subst i
            rw [show z j = b from Chain.set_self _ _ _]
            exact ⟨mb,(P.lane_before hj _).mpr hb⟩
          · rw [show z i = P.rayTail e i from Chain.set_other _ h _]
            exact P.final_iff.mp ray.1 i
        · rw [show z P.last = P.rayTail e P.last from Chain.set_other _ (Ne.symm hj) _]
          exact ray.2
      have h := congrFun (eq _ zg) j
      rw [show z j = b from Chain.set_self _ _ _,P.rayTail_eq,
        Chain.set_other _ hj] at h
      exact h

theorem blue_single (simple : P.SingleSteps) {x : State k} (bx : P.Blue x) : x = P.R := by
  funext i
  by_cases h : i = P.last
  · subst i
    exact bx.2.trans P.right_blue.2.symm
  · have hi := P.before_last h
    have a := P.final_iff.mp bx.1 i
    exact simple i.succ (by simp) (by simp; omega) _ a.1 ((P.lane_before h _).mp a.2)

end Ring
end Pivot
