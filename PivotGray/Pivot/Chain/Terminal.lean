module
public import Pivot.Chain.OneEnded
public import Pivot.Chain.Reverse
public import Pivot.Chain.Redirect

/-! # Splitting a binary endpoint

After promoting the last coordinate, classify the rows according to the
first root met from the penultimate coordinate. In one class both last
labels are available; in the other only the right exit is available.
-/
@[expose] public section
namespace Pivot.Line

variable {k n : Nat}

/-- No usable label at this coordinate besides the two designated labels. -/
def Binary (G : Line n) (l r : State n) (i : Fin n) : Prop :=
  ∀ a ∈ G.labels i, G.head i a = some i ∨ a = l i ∨ a = r i

theorem binary_mirror (G : Line n) {l r : State n} {i : Fin n}
    (h : Binary G l r i) :
    Binary (mirror G) (reflect r) (reflect l) i.rev := by
  intro a hm
  simp only [mirror,reflect,Function.comp_apply,Fin.rev_rev] at hm ⊢
  rcases h a hm with e | e | e
  · exact .inl (by simp [e])
  · exact .inr (.inr e)
  · exact .inr (.inl e)

theorem break_flip (G : Line n) {r w : State n} (hr : Forward G r)
    (hc : Closing G r) (br : Break G r w) : Flip r w := by
  obtain ⟨i,ex,e⟩ := br
  refine ⟨i,?_,fun j hj => (e j hj).symm⟩
  intro he
  have no : G.head i (r i) = none := by rw [he,ex.2]
  by_cases hi : i.val + 1 < n
  · rw [(hr i hi).2] at no
    simp [rightHead,hi] at no
  · rw [(hc i (by omega)).2] at no
    contradiction

theorem single_escapes {p : Fin 1 → Option (Fin 1)} (h : Escapes p 0) : p 0 = none := by
  have aux : ∀ i, Escapes p i → p 0 = none := by
    intro i hi
    induction hi with
    | @exit j e => have : j = 0 := (by omega); exact this ▸ e
    | step _ _ ih => exact ih
  exact aux _ h

theorem single_valid (P : Line 1) (a : Nat) :
    P.Valid (fun _ => a) ↔ a ∈ P.labels 0 ∧ P.head 0 a = none := by
  constructor
  · intro h; exact ⟨h.1 0,single_escapes (h.2 0)⟩
  · rintro ⟨mem,he⟩
    exact ⟨fun i => by have : i = 0 := (by omega); subst i; exact mem,
      fun i => by have : i = 0 := (by omega); subst i; exact .exit he⟩

variable (G : Line (k+1)) {l r : State (k+1)} (hk : 0 < k)

/-- Promote the last coordinate. -/
def terminal (k : Nat) : Split (Fin 1) (Fin k) (Fin (k+1)) := (interval k 1).swap

@[simp] theorem terminal_lo : (terminal k).lo 0 = Fin.last k := rfl
@[simp] theorem terminal_hi (i : Fin k) : (terminal k).hi i = i.castAdd 1 := rfl

theorem terminal_valid (x : State k) (a : Nat) :
    G.Valid (addLast x a) ↔ (G.exterior (terminal k)).Valid x ∧
      a ∈ G.labels (Fin.last k) ∧
      (terminal k).resolve (G.fixed (terminal k) x) (G.head (Fin.last k) a) = none := by
  have e : addLast x a = (terminal k).paste (fun _ => a) x := by
    simp [addLast,terminal]
  rw [e,G.pasted_valid,single_valid]
  rfl

/-- Class V: the penultimate coordinate reaches the old sink. -/
noncomputable def Vzone := G.redirect (terminal k) (lastPos k hk) (· = none)

/-- Class W: the penultimate coordinate reaches the promoted endpoint. -/
noncomputable def Wzone := G.redirect (terminal k) (lastPos k hk) (· ≠ none)

theorem terminal_partition (x : State k) :
    ((Vzone G hk).Valid x ∨ (Wzone G hk).Valid x) ↔
      (G.exterior (terminal k)).Valid x := by
  rw [Vzone,Wzone,Net.redirect_valid,Net.redirect_valid,← and_or_left]
  exact and_iff_left (Classical.em _)

theorem terminal_disjoint (x : State k) (v : (Vzone G hk).Valid x)
    (w : (Wzone G hk).Valid x) : False := by
  rw [Vzone,Net.redirect_valid] at v
  rw [Wzone,Net.redirect_valid] at w
  exact w.2 v.2

theorem terminal_left (hl : Left G l) (x : State k) :
    G.Valid (addLast x (l (Fin.last k))) ↔ (Vzone G hk).Valid x := by
  have he : G.head (Fin.last k) (l (Fin.last k)) =
      some ((terminal k).hi (lastPos k hk)) :=
    (hl _).2.trans (by simp [leftHead,hk,lastPos])
  rw [terminal_valid G,he,and_iff_right (hl _).1,Vzone,Net.redirect_valid]

theorem terminal_right (hr : Right G r) (x : State k) :
    G.Valid (addLast x (r (Fin.last k))) ↔ (G.exterior (terminal k)).Valid x := by
  have he : G.head (Fin.last k) (r (Fin.last k)) = none :=
    (hr _).2.trans (by simp [rightHead])
  rw [terminal_valid G,he,and_iff_right (hr _).1,Split.resolve_none]
  simp

theorem zone_forward (test : Option (Fin 1) → Prop) (hr : Right G r) :
    Forward (G.redirect (terminal k) (lastPos k hk) test) (r ∘ Fin.castAdd 1) := by
  intro i hi
  refine ⟨(hr _).1,?_⟩
  have he := (hr (i.castAdd 1)).2.trans (right_lo i hi)
  exact (G.redirect_hi (terminal k) (lastPos k hk) test
    (i := ⟨i.val+1,hi⟩) he).trans (by simp [rightHead,hi])

theorem zone_backward (test : Option (Fin 1) → Prop) (hl : Left G l) :
    Backward (G.redirect (terminal k) (lastPos k hk) test) (l ∘ Fin.castAdd 1) := by
  intro i hi
  refine ⟨(hl _).1,?_⟩
  let j : Fin k := ⟨i.val-1,by omega⟩
  have he : G.head (i.castAdd 1) (l (i.castAdd 1)) = some (j.castAdd 1) :=
    (hl _).2.trans (by simp [leftHead,j,hi])
  exact (G.redirect_hi (terminal k) (lastPos k hk) test (i := j) he).trans
    (by simp [leftHead,j,hi])

theorem zone_left (hl : Left G l) : Left (Vzone G hk) (l ∘ Fin.castAdd 1) := by
  intro i
  by_cases hi : 0 < i.val
  · exact zone_backward G hk _ hl i hi
  · refine ⟨(hl _).1,?_⟩
    have he : G.head (i.castAdd 1) (l (i.castAdd 1)) = none :=
      (hl _).2.trans (by simp [leftHead,hi])
    exact (G.redirect_none (terminal k) (lastPos k hk) (· = none) he).trans
      (by simp [Split.gate,leftHead,hi])

theorem zone_right (hr : Right G r) : Right (Wzone G hk) (r ∘ Fin.castAdd 1) := by
  intro i
  by_cases hi : i.val + 1 < k
  · exact zone_forward G hk _ hr i hi
  · refine ⟨(hr _).1,?_⟩
    have he := (hr (i.castAdd 1)).2.trans (right_lo_last i (by omega) (by decide : 0 < 1))
    exact (G.redirect_lo (terminal k) (lastPos k hk) (· ≠ none) (i := 0) he).trans
      (by simp [Split.gate,rightHead,hi])

theorem zone_closing (hl : Left G l) :
    Closing (mirror (Wzone G hk)) (reflect (l ∘ Fin.castAdd 1)) := by
  intro i hi
  refine ⟨(hl _).1,?_⟩
  have he : G.head (i.rev.castAdd 1) (l (i.rev.castAdd 1)) = none :=
    (hl _).2.trans (by simp [leftHead,hi])
  have p : (Wzone G hk).head i.rev (l (i.rev.castAdd 1)) = some (lastPos k hk) :=
    (G.redirect_none (terminal k) (lastPos k hk) (· ≠ none) he).trans (by simp [Split.gate])
  simp [mirror,reflect,p,lastPos,Fin.ext_iff,Fin.val_rev]; omega

theorem zoneA (hl : Left G l) (hr : Right G r) (ha : A k) :
    ∃ w, Hamilton (Vzone G hk).Valid Flip (l ∘ Fin.castAdd 1) w :=
  ha _ _ _ (zone_left G hk hl) (zone_forward G hk (· = none) hr)

theorem zoneB (hl : Left G l) (hr : Right G r) (ne : ∀ i, l i ≠ r i) (hb : B k) :
    ∃ w, Flip (l ∘ Fin.castAdd 1) w ∧ Hamilton (Wzone G hk).Valid Flip w (r ∘ Fin.castAdd 1) := by
  let W := Wzone G hk
  have h1 := mirror_left W (zone_right G hk hr)
  have h2 := mirror_forward W (zone_backward G hk (· ≠ none) hl)
  have h3 := zone_closing G hk hl
  obtain ⟨w,b,p⟩ := hb (mirror W) _ _ h1 h2 h3 (fun _ => Ne.symm (ne _))
  refine ⟨reflect w,?_,?_⟩
  · simpa using flip_reflect (break_flip (mirror W) h2 h3 b)
  · simpa using mirror_path W (p.rev Flip.symm)

def layer (P : State k → Prop) (a : Nat) (z : State (k+1)) : Prop :=
  P (z ∘ Fin.castAdd 1) ∧ z (Fin.last k) = a

theorem layer_path {P : State k → Prop} {u v : State k}
    (p : Hamilton P Flip u v) (a : Nat) :
    Hamilton (layer P a) Flip (addLast u a) (addLast v a) := by
  refine p.map (fun x => addLast x a) (fun _ _ _ _ e => (addLast_inj e).1)
    (fun _ _ _ _ edge => addLast_flip (.inl ⟨edge,rfl⟩)) ?_
  intro z
  constructor
  · rintro ⟨hz,e⟩
    exact ⟨_,hz,by rw [← e,addLast_eta]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by simpa [Function.comp_def] using hx,addLast_high _ _⟩

theorem cannot_loop (G : Line n) {z : State n} (hz : G.Valid z) (i : Fin n) :
    G.head i (z i) ≠ some i := by
  suffices ∀ j, Escapes (G.parent z) j → G.parent z j ≠ some j from this _ (hz.2 i)
  intro j hj
  induction hj with
  | exit e => simp [e]
  | @step j t h _ ih =>
    intro he
    have e := Option.some.inj (h.symm.trans he)
    subst t; exact ih h

theorem terminal_cover (hl : Left G l) (hr : Right G r)
    (hb : Binary G l r (Fin.last k)) (z : State (k+1)) :
    (layer (Vzone G hk).Valid (l (Fin.last k)) z ∨
      layer (Vzone G hk).Valid (r (Fin.last k)) z ∨
      layer (Wzone G hk).Valid (r (Fin.last k)) z) ↔ G.Valid z := by
  let x := z ∘ Fin.castAdd 1
  let i := Fin.last k
  have v : G.Valid (addLast x (l i)) ↔ (Vzone G hk).Valid x := terminal_left G hk hl x
  have vw : G.Valid (addLast x (r i)) ↔ (Vzone G hk).Valid x ∨ (Wzone G hk).Valid x :=
    (terminal_right G hr x).trans (terminal_partition G hk x).symm
  change ((_ ∧ z i = l i) ∨ (_ ∧ z i = r i) ∨ (_ ∧ z i = r i)) ↔ G.Valid z
  rw [← or_and_right]
  constructor
  · rintro (⟨hx,e⟩ | ⟨hx,e⟩)
    · have h := v.mpr hx
      rw [← e] at h
      exact (addLast_eta z) ▸ h
    · have h := vw.mpr hx
      rw [← e] at h
      exact (addLast_eta z) ▸ h
  · intro hz
    have h : G.Valid (addLast x (z i)) := by unfold x i; rw [addLast_eta]; exact hz
    rcases hb (z i) (hz.1 i) with loop | e | e
    · exact False.elim (cannot_loop G hz i loop)
    · exact .inl ⟨v.mp (by rw [← e]; exact h),e⟩
    · exact .inr ⟨vw.mp (by rw [← e]; exact h),e⟩

/-- Double the V path. In the right layer the two remaining segments
are joined by a break of the clockwise assignment in the reversed line. -/
theorem binaryLast (hk : 0 < k) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (hb : Binary G l r (Fin.last k))
    (ha : A k) (hc : B k) : Hamilton G.Valid Flip l r := by
  let i := Fin.last k
  obtain ⟨u,p⟩ := zoneA G hk hl hr ha
  obtain ⟨w,f,q⟩ := zoneB G hk hl hr ne hc
  have tail := (layer_path (p.rev Flip.symm) (r i)).join (layer_path q (r i))
    (fun _ h₁ h₂ => terminal_disjoint G hk _ h₁.1 h₂.1)
    (addLast_flip (.inl ⟨f,rfl⟩))
  have front := layer_path p (l i)
  have all := front.join tail
    (fun _ h h' => ne i (h.2.symm.trans (h'.elim And.right And.right)))
    (addLast_flip (.inr ⟨rfl,ne i⟩))
  have full := all.congr (terminal_cover G hk hl hr hb)
  unfold i at full
  rw [addLast_eta,addLast_eta] at full
  exact full

theorem binary (C : Chain n) (hn : 2 < n) (h : ∀ j, j < n → H j)
    (endpt : ∃ i, (i.val = 0 ∨ i.val+1 = n) ∧ Binary C.net C.left C.right i) :
    Hamilton C.Valid Flip C.left C.right := by
  cases n with
  | zero => omega
  | succ k =>
    have hk : 0 < k := by omega
    have hl : Left C.net C.left := fun i => ⟨C.left_mem i,C.head_left i⟩
    have hr : Right C.net C.right := fun i => ⟨C.right_mem i,C.head_right i⟩
    have ha : A k := oneEndedA (fun j hj => h j (by omega))
    have hc : B k := oneEndedB hk (fun j hj => h j (by omega))
    obtain ⟨i,hi,hb⟩ := endpt
    rcases hi with hi | hi
    · have e : i.rev = Fin.last k := by simp [Fin.ext_iff,Fin.val_rev,hi]
      have hb' := binary_mirror C.net hb
      rw [e] at hb'
      have p := binaryLast (mirror C.net) hk (mirror_left C.net hr) (mirror_right C.net hl)
        (fun _ => Ne.symm (C.diff _)) hb' ha hc
      have q := mirror_path C.net (p.rev Flip.symm)
      rw [reflect_twice,reflect_twice] at q
      exact q
    · have e : i = Fin.last k := Fin.ext (by simp; omega)
      subst i
      exact binaryLast C.net hk hl hr C.diff hb ha hc

end Pivot.Line
