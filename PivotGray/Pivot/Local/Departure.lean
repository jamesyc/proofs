module
public import Pivot.Chain.Induction
public import Pivot.Chain.Criterion
public import Pivot.Local.Corridor

/-!
# The first departure from the right state

The early right steps determine an exit and hence a suffix. Over this
suffix the labels of one colour on the departing vertex form a clique.
We list the whole clique at once, so repeated exits never require a
simplicity hypothesis.
-/
@[expose] public section
namespace Pivot.Line

variable {n k m : Nat}

/-- Inward-pair statement at smaller sizes. -/
def InwardRule (n : Nat) : Prop :=
  ∀ (G : Line n) {l r p q : State n}, 0 < n → (∀ j, j ≤ n → H j) →
  Left G l → Right G r → (∀ i, l i ≠ r i) → ¬ HasJump G →
  Inward G l r p → Inward G l r q → p ≠ q → Hamilton G.Valid Flip p q

def SingleForward (G : Line n) (r : State n) : Prop :=
  ∀ i : Fin n, i.val + 1 < n → ∀ a ∈ G.labels i, G.head i a = rightHead i → a = r i

/-- A first departure, excluding the distinguished right exit itself. -/
def Departs (r x : State n) (i : Fin n) :=
  (∀ j : Fin n, j.val < i.val → x j = r j) ∧ x i ≠ r i

theorem Departs.unique {r x : State n} {i j : Fin n}
    (p : Departs r x i) (q : Departs r x j) : i = j := by
  have a : ¬ i.val < j.val := fun h => p.2 (q.1 i h)
  have b : ¬ j.val < i.val := fun h => q.2 (p.1 j h)
  omega

theorem minIndex (P : Fin n → Prop) (yes : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i.val ≤ j.val := by
  obtain ⟨i,hi,le⟩ := bounded_max (fun i : Fin n => n-i.val) P yes n (by intros; omega)
  exact ⟨i,hi,fun j hj => by have := le _ hj; omega⟩

theorem departure {x r : State n} (ne : x ≠ r) : ∃ i, Departs r x i := by
  have ex : ∃ i, x i ≠ r i := by
    apply Classical.byContradiction
    intro no
    exact ne (funext (fun i => Classical.byContradiction (fun d => no ⟨i,d⟩)))
  obtain ⟨i,hi,le⟩ := minIndex _ ex
  refine ⟨i,fun j hj => ?_,hi⟩
  exact Classical.byContradiction fun d => Nat.not_lt_of_le (le j d) hj

theorem departure_exit (G : Line n) {r x : State n} (hr : Right G r) (nj : ¬ HasJump G)
    (single : SingleForward G r) (hx : G.Valid x) {i : Fin n}
    (p : Departs r x i) : Exit G i (x i) := by
  refine ⟨hx.1 _,?_⟩
  cases e : G.head i (x i) with
  | none => rfl
  | some t =>
    have le : t.val ≤ i.val+1 := Nat.le_of_not_lt (fun a => nj ⟨i,t,a,_,hx.1 i,e⟩)
    have lt : i.val < t.val := by
      apply Classical.byContradiction
      intro back
      suffices ∀ j, Escapes (G.parent x) j → j.val ≤ i.val → False from
        this i (hx.2 i) (Nat.le_refl _)
      intro j hj
      induction hj with
      | @exit j eq =>
        intro h
        change G.head j (x j) = none at eq
        by_cases ji : j = i
        · subst j; rw [e] at eq; contradiction
        · rw [p.1 j (by omega),(hr j).2] at eq
          simp [rightHead,show j.val+1<n by omega] at eq
      | @step j v eq _ ih =>
        intro h
        apply ih
        by_cases ji : j = i
        · subst j
          have tv : v = t := Option.some.inj (eq.symm.trans e)
          omega
        · have bnd : v.val ≤ j.val+1 := Nat.le_of_not_lt (fun a => nj ⟨j,v,a,_,hx.1 j,eq⟩)
          omega
    exact (p.2 (single i (by omega) _ (hx.1 i) (by
      rw [e]; simp [rightHead,show i.val+1<n by omega,Fin.ext_iff]; omega))).elim

namespace Departure

def ridge (l r : State n) (i : Fin n) : State n :=
  fun j => if i.val < j.val then l j else r j

def inward (l r : State n) (i : Fin n) (a : Nat) : State n :=
  Chain.set (ridge l r i) i a

@[simp] theorem middle (l r : State n) (i : Fin n) (a : Nat) : inward l r i a i = a :=
  Chain.set_self _ _ _

theorem lower {i j : Fin n} {l r : State n} {a : Nat} (h : j.val < i.val) :
    inward l r i a j = r j := by
  rw [inward,Chain.set_other _ (by omega)]
  simp [ridge,show ¬ i.val < j.val by omega]

theorem upper {i j : Fin n} {l r : State n} {a : Nat} (h : i.val < j.val) :
    inward l r i a j = l j := by
  rw [inward,Chain.set_other _ (by omega)]
  simp [ridge,h]

theorem flip_set {x : State n} {i : Fin n} {a : Nat} (ne : a ≠ x i) :
    Flip (Chain.set x i a) x :=
  ⟨i,by rw [Chain.set_self]; exact ne,fun j hj => Chain.set_other _ hj _⟩

variable (G : Line n) (l r : State n) (C : Fin n → Nat → Prop)

def Allowed (i : Fin n) (a : Nat) := Exit G i a ∧ a ≠ r i ∧ C i a

def Block (i : Fin n) (x : State n) :=
  G.Valid x ∧ Departs r x i ∧ Allowed G r C i (x i)

def Segment (i : Fin n) (x : State n) :=
  ∃ j, i.val ≤ j.val ∧ Block G r C j x

def Source (i : Fin n) (p : State n) :=
  p = ridge l r i ∨ ∃ j a, i.val < j.val ∧ Allowed G r (fun k b => ¬ C k b) j a ∧
    p = inward l r j a

def Target (i : Fin n) (q : State n) :=
  q = r ∨ ∃ j a, i.val < j.val ∧ Allowed G r C j a ∧ q = inward l r j a

variable {G l r C} {i : Fin n} {p q : State n}

theorem Source.before (src : Source G l r C i p) {j : Fin n} (hj : j.val ≤ i.val) :
    p j = r j := by
  rcases src with rfl|⟨s,a,_,_,rfl⟩
  · simp [ridge,Nat.not_lt.mpr hj]
  · exact lower (by omega)

theorem Target.before (tgt : Target G l r C i q) {j : Fin n} (hj : j.val ≤ i.val) :
    q j = r j := by
  rcases tgt with rfl|⟨s,a,_,_,rfl⟩
  · rfl
  · exact lower (by omega)

/-- A genuine exit away from the left end is not a left step. -/
theorem notLeft (hl : Left G l) {j : Fin n} (hj : 0 < j.val) {a : Nat}
    (e : Exit G j a) : a ≠ l j := by
  intro eq
  have h := e.2
  rw [eq,(hl _).2] at h
  simp [leftHead,hj] at h

theorem separated (hl : Left G l) (ne : ∀ j, l j ≠ r j)
    (src : Source G l r C i p) (tgt : Target G l r C i q) (hn : i.val+1<n) :
    ∃ j, i.val < j.val ∧ p j ≠ q j := by
  rcases src with rfl|⟨s,a,hs,sa,rfl⟩ <;> rcases tgt with rfl|⟨t,b,ht,tb,rfl⟩
  · let j : Fin n := ⟨i.val+1,hn⟩
    exact ⟨j,by simp [j],by simpa [ridge,j] using ne j⟩
  · refine ⟨t,ht,?_⟩
    rw [middle]
    simpa [ridge,ht] using Ne.symm (notLeft hl (by omega) tb.1)
  · exact ⟨s,hs,by rw [middle]; exact sa.2.1⟩
  · by_cases st : s = t
    · subst t
      exact ⟨s,hs,by rw [middle,middle]; rintro rfl; exact sa.2.2 tb.2.2⟩
    · by_cases lt : s.val < t.val
      · exact ⟨s,hs,by rw [middle,lower lt]; exact sa.2.1⟩
      · exact ⟨t,ht,by rw [middle,lower (by omega)]; exact Ne.symm tb.2.1⟩

section Suffix

variable {F : Line (k+1+m)} {u v : State (k+1+m)}
  {D : Fin (k+1+m) → Nat → Prop} {x y : State (k+1+m)}
  {s : Fin (k+1+m)} {a : Nat}

theorem suffix_inward (hs : k < s.val) (ex : Exit F s a) :
    Inward (F.exterior (interval (k+1) m)) (u ∘ Fin.natAdd (k+1))
      (v ∘ Fin.natAdd (k+1)) (inward u v s a ∘ Fin.natAdd (k+1)) := by
  let j : Fin m := ⟨s.val-(k+1),by omega⟩
  have eq : j.natAdd (k+1) = s := Fin.ext (by simp [j]; omega)
  refine ⟨j,?_,?_,?_⟩
  · change inward u v s a (j.natAdd (k+1)) ∈ F.labels (j.natAdd (k+1)) ∧
      (interval (k+1) m).outside
        (F.head (j.natAdd (k+1)) (inward u v s a (j.natAdd (k+1)))) = none
    rw [eq,middle,ex.2]; exact ⟨ex.1,rfl⟩
  · intro b hb
    exact lower (by simp [j] at hb; simp; omega)
  · intro b hb
    exact upper (by simp [j] at hb; simp; omega)

theorem suffix_no_jump (nj : ¬ HasJump F) :
    ¬ HasJump (F.exterior (interval (k+1) m)) := by
  rintro ⟨i,j,ij,b,mem,h⟩
  let E := interval (k+1) m
  change E.outside (F.head (E.hi i) b) = some j at h
  cases e : F.head (E.hi i) b with
  | none => rw [e,Split.outside_none] at h; contradiction
  | some w =>
    rcases E.onto w with ⟨a,rfl⟩|⟨t,rfl⟩
    · rw [e,Split.outside_lo] at h; contradiction
    · rw [e,Split.outside_hi] at h
      have eq : t = j := Option.some.inj h
      subst t
      exact nj ⟨E.hi i,E.hi j,by simp [E]; omega,b,mem,e⟩

theorem suffix_path (ih : ∀ j, j ≤ k+1+m → H j)
    (rule : ∀ j, j < k+1+m → InwardRule j)
    (hl : Left F u) (hr : Right F v) (ne : ∀ j, u j ≠ v j) (nj : ¬ HasJump F)
    (src : Source F u v D ((Fin.last k).castAdd m) x)
    (tgt : Target F u v D ((Fin.last k).castAdd m) y) :
    Hamilton (F.exterior (interval (k+1) m)).Valid Flip
      (x ∘ Fin.natAdd (k+1)) (y ∘ Fin.natAdd (k+1)) := by
  by_cases hm : 0 < m
  · apply rule m (by omega) _ hm (fun j hj => ih _ (by omega))
      (ext_left _ hl) (ext_right _ hr) (fun j => ne _) (suffix_no_jump nj)
    · rcases src with rfl|⟨s,b,hs,hb,rfl⟩
      · let j : Fin m := ⟨0,hm⟩
        have eq : ridge u v ((Fin.last k).castAdd m) ∘ Fin.natAdd (k+1) =
            u ∘ Fin.natAdd (k+1) := by
          funext b
          simp [ridge,show k<k+1+b.val by omega]
        rw [eq]
        exact ⟨j,⟨(ext_left F hl j).1,(ext_left F hl j).2.trans (by simp [leftHead,j])⟩,
          by intro i h; simp [j] at h,fun _ _ => rfl⟩
      · exact suffix_inward hs hb.1
    · rcases tgt with rfl|⟨s,b,hs,hb,rfl⟩
      · let j := lastPos m hm
        have hj : j.val+1=m := lastPos_spec hm
        exact ⟨j,⟨(ext_right F hr j).1,(ext_right F hr j).2.trans (by simp [rightHead,hj])⟩,
          fun _ _ => rfl,by intro i hi; omega⟩
      · exact suffix_inward hs hb.1
    · obtain ⟨s,hs,neq⟩ := separated hl ne src tgt (by simp; omega)
      intro eq
      let j : Fin m := ⟨s.val-(k+1),by simp at hs; omega⟩
      have e : j.natAdd (k+1) = s := Fin.ext (by simp at hs; simp [j]; omega)
      apply neq
      simpa only [Function.comp_apply,e] using congrFun eq j
  · have e : m = 0 := by omega
    subst m
    have u0 : ∀ z t : State 0, z = t := by intro z t; funext i; exact Fin.elim0 i
    have eq := u0 (y ∘ Fin.natAdd (k+1)) (x ∘ Fin.natAdd (k+1))
    rw [eq]
    exact (Hamilton.singleton _ Flip).congr (fun z => ⟨fun _ => ⟨fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩,fun _ => u0 _ _⟩)

end Suffix

end Departure
end Pivot.Line

