module
public import Pivot.Chain.Chord

/-!
# Neighbours of a defective row

When an exterior coordinate changes, all redirected heads change
from one common value to one common value. For an A neighbour, an
exit away from the first vertex forces all additional nonloop
choices there to be exits. For an F neighbour, a forward jump at
the first vertex precludes any change in the exit set.
-/
@[expose] public section
namespace Pivot
open Line Defects

namespace Ring
variable {k : Nat} (P : Ring k)

def StartJump : Prop :=
  ∃ t : Fin (k+1), 1 < t.val ∧ ∃ b ∈ P.G.labels 0, P.G.head 0 b = some t

def Pure : Prop :=
  ∀ i : Fin (k+1), 0 < i.val → ∀ b ∈ P.G.labels i,
    b = P.l i ∨ b = P.c i ∨ P.G.head i b = some i ∨ P.G.head i b = none

def EndsOnly (e : Nat) : Prop :=
  ∀ i b, Exit P.G i b → (i = 0 ∧ b = P.a) ∨ (i = Fin.last k ∧ b = e)

def SimpleUntil (t : Fin (k+1)) : Prop :=
  ∀ i : Fin (k+1), 0 < i.val → i.val < k → ∀ b ∈ P.G.labels i,
    P.G.head i b = rightHead i → b = P.c i ∨ i.val+1 = t.val

theorem base_loops (bare : P.base.Bare) (i : Fin (k+1)) (hi : 0 < i.val)
    (b : Nat) (mb : b ∈ P.G.labels i) :
    b = P.l i ∨ b = P.c i ∨ P.G.head i b = some i := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i =>
    rcases bare i b mb with a | a | loop
    · exact .inl a
    · exact .inr (.inl a)
    right; right
    change (removeFirst k).outside (P.G.head i.succ b) = some i at loop
    cases e : P.G.head i.succ b with
    | none => rw [e,Split.outside_none] at loop; contradiction
    | some j =>
      rcases (removeFirst k).onto j with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · rw [e,Split.outside_lo] at loop; contradiction
      · rw [e,Split.outside_hi] at loop
        exact congrArg (fun t => some t.succ) (Option.some.inj loop)

theorem pure_single (pure : P.Pure) : P.SingleSteps := by
  intro i pos lt b mb fw
  rcases pure i pos b mb with l | c | loop | ex
  · rw [l,(P.left _).2] at fw
    exact (left_right_ne (by omega) fw).elim
  · exact c
  · rw [loop] at fw
    simp [rightHead,lt,Fin.ext_iff] at fw
  · rw [ex] at fw
    simp [rightHead,lt] at fw

theorem pure_start (pure : P.Pure) (j : HasJump P.G) : P.StartJump := by
  obtain ⟨i,t,lt,b,mb,h⟩ := j
  by_cases z : i = 0
  · subst i
    exact ⟨t,lt,b,mb,h⟩
  have pos : 0 < i.val := by have : (0 : Fin (k+1)).val = 0 := rfl; omega
  have f : i.val < k := by omega
  rcases pure _ pos _ mb with l | c | loop | ex
  · rw [l,(P.left _).2] at h
    simp [leftHead,pos,Fin.ext_iff] at h
    omega
  · rw [c,(P.forward _ (by omega)).2] at h
    simp [rightHead,f,Fin.ext_iff] at h
    omega
  · have := Option.some.inj (loop.symm.trans h)
    omega
  · rw [ex] at h; contradiction

theorem wide_jump (j : P.StartJump) : ¬ Binary P.G P.l P.c 0 := by
  obtain ⟨t,ht,b,mb,h⟩ := j
  intro bin
  rcases bin b mb with loop | a | c
  · have := Option.some.inj (loop.symm.trans h)
    subst t; contradiction
  · rw [a,(P.left _).2] at h
    contradiction
  · rw [c,(P.forward _ (by simp; omega)).2] at h
    simp [rightHead,show 0 < k by omega,Fin.ext_iff] at h
    omega

theorem wide_extra {b : Nat} (hb : P.ExtraFirst b) : ¬ Binary P.G P.l P.c 0 := by
  intro bin
  rcases bin b hb.2.1 with loop | l | c
  · exact (P.exits_usable hb.2).2 loop
  · exact hb.1 l
  · exact P.step_nonexit (c ▸ hb.2)

theorem ends_single {e : Nat} (ends : P.EndsOnly e) (b : Nat) (hb : Exit P.G 0 b) :
    b = P.a := by
  rcases ends _ _ hb with h | h
  · exact h.2
  · have hk := P.size
    have he := congrArg Fin.val h.1
    simp only [Fin.val_zero,Fin.val_last] at he
    omega

theorem ends_unique {e : Nat} (ends : P.EndsOnly e) (j : Nat) (hj : P.LastExit j) :
    j = e := by
  rcases ends _ _ hj with h | h
  · have hk := P.size
    have he := congrArg Fin.val h.1
    simp only [Fin.val_zero,Fin.val_last] at he
    omega
  · exact h.2

theorem F_ends {e : Nat} (bad : P.TypeF e) : P.EndsOnly e := by
  intro i b hb
  by_cases z : i = 0
  · subst i; exact .inl ⟨rfl,bad.single _ hb⟩
  by_cases t : i = Fin.last k
  · subst i; exact .inr ⟨rfl,bad.unique _ hb⟩
  have hk : (Fin.last k).val = k := rfl
  have h0 : (0 : Fin (k+1)).val = 0 := rfl
  exact (bad.no_internal ⟨i,by omega,by omega,b,hb⟩).elim

end Ring

namespace Scene
variable {k m : Nat} (S : Scene k m) {g y : State m} {A F : Nat → Prop}

theorem fromA (req : S.layout.Requests g A F) {b : Nat} (hb : A b) :
    (S.ring g).ExtraFirst b ∧ ∃ d, S.rows d ∧ Flip d g ∧ (S.ring d).TypeA b := by
  obtain ⟨ag,d,ad,bad,f⟩ := req.1 b hb
  exact ⟨ag.2,d,ad.1,f,(S.ring d).kind_eq.mp bad⟩

theorem fromF (req : S.layout.Requests g A F) {e : Nat} (he : F e) :
    (S.ring g).LastExit e ∧ ∃ d, S.rows d ∧ Flip d g ∧ (S.ring d).TypeF e := by
  obtain ⟨ag,d,ad,bad,f⟩ := req.2 e he
  exact ⟨ag.2,d,ad.1,Flip.symm f,(S.ring d).kind_eq.mp bad⟩

theorem afterA (hg : S.rows g) (hy : S.rows y) (f : Flip y g)
    {b : Nat} (bad : (S.ring y).TypeA b) (ex : ¬ onlyFirst (S.ring g).G) :
    (S.ring g).Pure := by
  obtain ⟨j,change⟩ := S.C.net.changed_heads S.D hy hg f
  have head : S.C.net.dest S.D g j = none := by
    apply Classical.byContradiction
    intro no
    apply ex
    intro i e he
    rcases change i e with eq | h
    · exact bad.only i e ⟨he.1,eq.trans he.2⟩
    · exact (no (h.2.symm.trans he.2)).elim
  intro i pos a ma
  rcases (S.ring y).base_loops bad.bare i pos a ma with l | c | loop
  · exact .inl l
  · exact .inr (.inl c)
  right; right
  rcases change i a with eq | h
  · exact .inl (eq.symm.trans loop)
  · exact .inr (h.2.trans head)

theorem afterF (hg : S.rows g) (hy : S.rows y) (f : Flip y g)
    {e : Nat} (bad : (S.ring y).TypeF e)
    {t : Fin (k+1)} (ht : 1 < t.val)
    (jump : ∃ b ∈ (S.ring g).G.labels 0, (S.ring g).G.head 0 b = some t) :
    (S.ring g).EndsOnly e ∧ (S.ring g).SimpleUntil t ∧ g ≠ S.final := by
  obtain ⟨j,change⟩ := S.C.net.changed_heads S.D hy hg f
  obtain ⟨b,mb,bh⟩ := jump
  have dest : S.C.net.dest S.D g j = some t := by
    rcases change 0 b with eq | h
    · exact (bad.no_jump ⟨0,t,ht,b,mb,eq.trans bh⟩).elim
    · exact h.2.symm.trans bh
  refine ⟨?_,?_,?_⟩
  · intro i a ha
    rcases change i a with eq | h
    · exact (S.ring y).F_ends bad i a ⟨ha.1,eq.trans ha.2⟩
    · have := (h.2.trans dest).symm.trans ha.2
      contradiction
  · intro i pos lt a ma step
    rcases change i a with eq | h
    · exact .inl (bad.simple i pos lt a ma (eq.trans step))
    · right
      have rt : rightHead i = some t := step.symm.trans (h.2.trans dest)
      simp [rightHead,lt,Fin.ext_iff] at rt
      exact rt
  · intro eq
    subst g
    exact (show (none : Option (Fin (k+1))) ≠ some t from nofun)
      ((final_dest _ S.right j).symm.trans dest)

theorem final_separate (req : S.layout.Requests S.final A F)
    {b e : Nat} (hb : A b) (he : F e) : False := by
  obtain ⟨ab,x,hx,cx,ba⟩ := S.fromA req hb
  obtain ⟨fe,y,hy,cy,bf⟩ := S.fromF req he
  obtain ⟨d,da⟩ := S.active_head (κ := .A b) (req.1 b hb).1
  obtain ⟨u,uf⟩ := S.active_head (κ := .F e) (req.2 e he).1
  have ax := ((da x).mp ⟨hx,ba.extra⟩).2
  have fy := ((uf y).mp ⟨hy,bf.terminal⟩).2
  have fx : S.C.net.dest S.D x u ≠ none := by
    intro h
    have z : (S.ring x).LastExit e := ((uf x).mpr ⟨hx,h⟩).2
    have hk := S.hk
    have := ba.only _ _ z
    simp only [Fin.val_last] at this
    omega
  have ay : S.C.net.dest S.D y d ≠ none := by
    intro h
    have z : (S.ring y).ExtraFirst b := ((da y).mpr ⟨hy,h⟩).2
    exact z.1 (bf.single _ z.2)
  exact final_exclusive _ S.right hx hy cx cy ax fx ay fy

end Scene
end Pivot
