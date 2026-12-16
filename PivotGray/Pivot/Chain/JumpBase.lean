module
public import Pivot.Chain.Clockwise
public import Pivot.Chain.Activity
public import Pivot.Local.Rails

/-! # The two classes of rows at a terminal jump

Every true exit is at an endpoint and the two exit labels are unique.
If the last vertex can point directly to the first, this provides a
third universal choice in the class avoiding the last vertex. We use
the appropriate two of the three universal labels as rails.
-/
@[expose] public section
namespace Pivot.Line
variable {k n : Nat}

def OnlyEnds (G : Line (k+1)) (l r : State (k+1)) : Prop :=
  ∀ i a, Exit G i a → (i = 0 ∧ a = l i) ∨ (i = Fin.last k ∧ a = r i)

theorem onlyEnds (C : Chain (k+1)) (hk : 0 < k) (s : C.Simple)
    (no : ¬ InternalExit C.net) : OnlyEnds C.net C.left C.right := by
  intro i a ex
  by_cases hi : i.val = 0
  · have e : i = 0 := Fin.ext hi
    refine .inl ⟨e,?_⟩
    rcases s.designated ex.1 (.inl (ex.2.trans (by simp [leftHead,hi]))) with d | d
    · exact d
    · have h := ex.2
      change C.head i a = none at h
      rw [d,C.head_right] at h
      simp [rightHead,hi,hk] at h
  · have hlast : i.val = k := by
      by_cases lt : i.val + 1 < k+1
      · exact False.elim (no ⟨i,by omega,lt,a,ex⟩)
      · omega
    refine .inr ⟨Fin.ext hlast,?_⟩
    rcases s.designated ex.1 (.inr (ex.2.trans (by simp [rightHead,hlast]))) with d | d
    · have h := ex.2
      change C.head i a = none at h
      rw [d,C.head_left] at h
      simp [leftHead,hlast,hk] at h
    · exact d

theorem hasExit (G : Line n) {z : State n} (hz : G.Valid z) (i : Fin n) :
    ∃ j, Exit G j (z j) := by
  have aux : ∀ j, Escapes (G.parent z) j → ∃ j, Exit G j (z j) := by
    intro j e
    induction e with
    | @exit t e => exact ⟨t,hz.1 t,e⟩
    | step _ _ ih => exact ih
  exact aux i (hz.2 i)

/-- Set the coordinates equal to a target state in increasing order.
The closure condition is imposed only on the initial corrected interval. -/
theorem orderedReset (S : State n → Prop) {x t : State n} (hx : S x)
    (safe : ∀ y, S y → ∀ i : Fin n, (∀ j : Fin n, j.val < i.val → y j = t j) →
      S (Chain.set y i (t i))) :
    ∃ W : State n → Prop, (∀ y, W y → S y) ∧ Hamilton W Flip x t := by
  suffices ∀ d m, d + m = n → ∀ y, S y → (∀ j : Fin n, j.val < m → y j = t j) →
      ∃ W : State n → Prop, (∀ z, W z → S z ∧ (∀ j : Fin n, j.val < m → z j = t j)) ∧
        Hamilton W Flip y t by
    obtain ⟨W,sub,p⟩ := this n 0 rfl x hx (by intro j; omega)
    exact ⟨W,fun y hy => (sub y hy).1,p⟩
  intro d
  induction d with
  | zero =>
    intro m hm y hy eq
    have e : y = t := funext fun j => eq j (by omega)
    subst y
    exact ⟨_,by rintro _ rfl; exact ⟨hy,eq⟩,Hamilton.singleton t _⟩
  | succ d ih =>
    intro m hm y hy eq
    let i : Fin n := ⟨m,by omega⟩
    have hi : i.val = m := rfl
    by_cases same : y i = t i
    · obtain ⟨W,sub,p⟩ := ih (m+1) (by omega) y hy (by
        intro j hj
        by_cases e : j = i
        · subst j; exact same
        · exact eq j (by omega))
      exact ⟨W,fun z hz => ⟨(sub z hz).1,fun j h => (sub z hz).2 j (by omega)⟩,p⟩
    · let w := Chain.set y i (t i)
      have hw := safe y hy i eq
      obtain ⟨W,sub,p⟩ := ih (m+1) (by omega) w hw (by
        intro j hj
        by_cases e : j = i
        · subst j; exact Chain.set_self _ _ _
        · exact (Chain.set_other y e _).trans (eq j (by omega)))
      have edge : Flip y w := ⟨i,by simpa [w] using same,
        fun j hj => (Chain.set_other y hj _).symm⟩
      have q := (Hamilton.singleton y Flip).join p
        (by rintro _ rfl hz; exact same ((sub _ hz).2 i (by omega))) edge
      exact ⟨_,by
        rintro z (rfl | hz)
        · exact ⟨hy,eq⟩
        · exact ⟨(sub z hz).1,fun j h => (sub z hz).2 j (by omega)⟩,q⟩

variable (G : Line (k+1)) {l r : State (k+1)} (hk : 0 < k)

theorem eitherExit (only : OnlyEnds G l r) (z : State (k+1)) (hz : G.Valid z) :
    z 0 = l 0 ∨ z (Fin.last k) = r (Fin.last k) := by
  obtain ⟨j,ex⟩ := hasExit G hz 0
  rcases only j _ ex with ⟨rfl,e⟩ | ⟨rfl,e⟩
  · exact .inl e
  · exact .inr e

theorem vFirst (hl : Left G l) (ne : ∀ i, l i ≠ r i) (only : OnlyEnds G l r)
    {x : State k} (hx : (Vzone G hk).Valid x) :
    x ⟨0,hk⟩ = l 0 := by
  have hp := (terminal_left G hk hl x).mpr hx
  have h := eitherExit G only _ hp
  rw [addLast_high] at h
  have h' := h.resolve_right (ne _)
  exact (addLast_low x _ ⟨0,hk⟩).symm.trans h'

theorem liftRows {S : State k → Prop} {x y : State k} {a b : Nat}
    (p : Hamilton (Sheet S (options G)) (StripAdj Flip) (x,a) (y,b)) :
    Hamilton (fun z => G.Valid z ∧ S (z ∘ Fin.castAdd 1)) Flip
      (addLast x a) (addLast y b) := by
  refine p.map (fun z => addLast z.1 z.2) ?_ ?_ ?_
  · rintro ⟨_,_⟩ _ ⟨_,_⟩ _ e
    exact Prod.ext (addLast_inj e).1 (addLast_inj e).2
  · rintro ⟨_,_⟩ _ ⟨_,_⟩ _ h; exact addLast_flip h
  · intro z
    constructor
    · rintro ⟨hz,hs⟩
      exact ⟨(z ∘ Fin.castAdd 1,z (Fin.last k)),
        ⟨hs,(mem_options G).mpr (by rw [addLast_eta]; exact hz)⟩,addLast_eta z⟩
    · rintro ⟨⟨x,a⟩,⟨hx,ha⟩,rfl⟩
      exact ⟨(mem_options G).mp ha,by simpa [Function.comp_def] using hx⟩

theorem allLeftOption (hl : Left G l) {a : Nat}
    (ma : a ∈ G.labels (Fin.last k)) (nonloop : G.head (Fin.last k) a ≠ some (Fin.last k)) :
    a ∈ options G (l ∘ Fin.castAdd 1) := by
  let u := l ∘ Fin.castAdd 1
  have hp : G.Valid (addLast u (l (Fin.last k))) := by
    rw [show addLast u _ = l from addLast_eta l]
    exact valid_left G hl
  apply (mem_options G).mpr
  apply replaceLast G hp ma
  cases e : G.head (Fin.last k) a with
  | none => exact .exit (by simp [Net.parent,e])
  | some j =>
    have hj : j.val < k := by
      have : j ≠ Fin.last k := fun eq => nonloop (by rw [e,eq])
      have hlast : (Fin.last k).val = k := rfl
      omega
    refine .step (j := j) (by simp [Net.parent,e]) (partial_left G hl (d := k) ?_ j hj)
    intro t ht
    exact addLast_low u a ⟨t.val,ht⟩

theorem vConnected (hl : Left G l) (a b : Nat) :
    PathConnected (Options (Vzone G hk).Valid (options G) a b) (StripAdj Flip) := by
  apply optionsConnected (a := l ∘ Fin.castAdd 1) Flip.symm
  intro x hx c hc _ _
  apply orderedReset _ ⟨hx,hc⟩
  rintro y ⟨hy,hc'⟩ i eq
  exact ⟨(terminal_left G hk hl _).mp
    (reset_one G hl y _ i ((terminal_left G hk hl y).mpr hy) eq),
    (mem_options G).mpr (reset_one G hl y c i ((mem_options G).mp hc') eq)⟩

theorem vUniversal (hl : Left G l) (ne : ∀ i, l i ≠ r i) (only : OnlyEnds G l r)
    {x : State k} (hx : (Vzone G hk).Valid x) {b : Nat}
    (mb : b ∈ G.labels (Fin.last k))
    (hb : G.head (Fin.last k) b = none ∨ G.head (Fin.last k) b = some 0) :
    b ∈ options G x := by
  apply (mem_options G).mpr
  apply replaceLast G ((terminal_left G hk hl x).mpr hx) mb
  rcases hb with e | e
  · exact .exit (by simp [Net.parent,e])
  · have ez : addLast x b 0 = l 0 := (addLast_low x b ⟨0,hk⟩).trans (vFirst G hk hl ne only hx)
    exact .step (j := 0) (by simp [Net.parent,e])
      (.exit (by simp [Net.parent,ez,(hl _).2,leftHead]))

/-- Any other label which is feasible above any row may be prescribed
at the all-left end of this return path. -/
theorem vPath (hk₂ : 1 < k) (hl : Left G l) (hr : Right G r)
    (ne : ∀ i, l i ≠ r i) (only : OnlyEnds G l r) (ha : A k)
    {j : Nat} (mj : j ∈ G.labels (Fin.last k)) (hj : G.head (Fin.last k) j = some 0)
    {x : State k} {d : Nat} (hx : G.Valid (addLast x d)) (hd : d ≠ l (Fin.last k)) :
    Hamilton (fun z => G.Valid z ∧ (Vzone G (by omega)).Valid (z ∘ Fin.castAdd 1))
      Flip l (addLast (l ∘ Fin.castAdd 1) d) := by
  have hk : 0 < k := by omega
  let i := Fin.last k
  have md : d ∈ G.labels i := by simpa [i] using hx.1 i
  have nonloop : G.head i d ≠ some i := by
    simpa [i] using cannot_loop G hx i
  have lne : l i ≠ j := by
    intro e
    have g := (hl i).2
    rw [e,hj] at g
    simp [leftHead,i,hk,Fin.ext_iff] at g
    omega
  have rne : r i ≠ j := by
    intro e
    have g := (hr i).2
    rw [e,hj] at g
    simp [rightHead,i] at g
  obtain ⟨b,bm,be,bn,bd⟩ : ∃ b, b ∈ G.labels i ∧
      (G.head i b = none ∨ G.head i b = some 0) ∧ l i ≠ b ∧ d ≠ b := by
    by_cases e : d = j
    · exact ⟨r i,(hr _).1,.inl ((hr _).2.trans (by simp [i,rightHead])),
        ne i,by rw [e]; exact Ne.symm rne⟩
    · exact ⟨j,mj,.inr hj,lne,e⟩
  obtain ⟨w,p⟩ := zoneA G hk hl hr ha
  have q := p.toOption Flip.symm bn
    (fun y hy => ⟨(mem_options G).mpr ((terminal_left G hk hl y).mpr hy),
      vUniversal G hk hl ne only hy bm be⟩) (vConnected G hk hl _ _)
    (d := d) ⟨⟨p.ends.1,allLeftOption G hl md nonloop⟩,hd,bd⟩
  have all := liftRows G q
  unfold i at all
  rw [addLast_eta] at all
  exact all

end Pivot.Line
