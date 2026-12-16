module
public import Pivot.Local.ClockPlain

/-!
# A pair of first exits

The two fixed exits give universal rails. The third label, pointing
to the second position, has connected support: any two valid parent
assignments can be joined while keeping every common choice fixed.
-/

@[expose] public section
namespace Pivot
variable {α β : Type} {S : α → Prop} {R : α → α → Prop}
    {u v : α} {X : α → List β} {i j : β}

/-- The two-rail parity correction with an optional connected graph.
Split the row order between two active rows, reserve a path through
the options, and enter its two ends from the respective exterior rows. -/
theorem Hamilton.equalEndsRails (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    {x y : α} (hx : S x) (hy : S y) (xy : x ≠ y)
    (ax : Active X i j x) (ay : Active X i j y) :
    Hamilton (Sheet S X) (StripAdj R) (u,i) (v,i) := by
  obtain ⟨a,b,p,L,U,orient,l,r,ds,em,lx,_⟩ := h.separate hx hy xy sym
  obtain ⟨k,hk,ak,bk⟩ := l.bookend sym ne (fun t ht => both t ((em t).mp (.inl ht)))
  obtain ⟨m,hm,am,bm⟩ := (r.rev sym).bookend sym ne
    (fun t ht => both t ((em t).mp (.inr ht)))
  obtain ⟨c,hc,ci,cj⟩ := ak ⟨x,lx,ax⟩
  obtain ⟨d,hd,di,dj⟩ := am ⟨y,r.ends.1,ay⟩
  obtain ⟨W,sub,g⟩ := conn (k,c) ⟨⟨(em k).mp (.inl hk),hc⟩,ci,cj⟩
    (m,d) ⟨⟨(em m).mp (.inr hm),hd⟩,di,dj⟩
  obtain ⟨_,first⟩ := bk W (fun t ht => (sub t ht).2)
  obtain ⟨_,last⟩ := bm W (fun t ht => (sub t ht).2)
  have lead := first.join g (fun _ a => a.2) (first.linkReservation g.ends.1)
  have joined := lead.join (last.rev (fun e => StripAdj.symmOf sym e))
    (fun t h hz => h.elim (fun a => ds _ a.1.1 hz.1.1) hz.2)
    (StripAdj.symmOf sym (last.linkReservation g.ends.2))
  have path : Hamilton (Sheet S X) (StripAdj R) (a,i) (b,i) := by
    apply joined.congr
    intro z
    constructor
    · rintro ((e|e)|e)
      · exact ⟨(em _).mp (.inl e.1.1),e.1.2⟩
      · exact (sub _ e).1
      · exact ⟨(em _).mp (.inr e.1.1),e.1.2⟩
    · intro hz
      by_cases w : W z
      · exact .inl (.inr w)
      rcases (em _).mpr hz.1 with l|r
      · exact .inl (.inl ⟨⟨l,hz.2⟩,w⟩)
      · exact .inr ⟨⟨r,hz.2⟩,w⟩
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact path
  · exact path.rev (fun e => StripAdj.symmOf sym e)

namespace Line
variable {n k : Nat} (G : Line n)

/-- Keep all currently common coordinates. A disagreement can be
corrected once the desired trajectory below it already agrees. -/
private theorem lastDisagreement {p q : State n} (hq : G.Valid q) (ne : p ≠ q) :
    ∃ i, p i ≠ q i ∧ Escapes (G.parent (Chain.set p i (q i))) i := by
  apply Classical.byContradiction
  intro none
  have ind : ∀ t, Escapes (G.parent q) t → p t = q t ∧
      ∀ y : State n, (∀ j, p j = q j → y j = q j) → Escapes (G.parent y) t := by
    intro t ht
    induction ht with
    | @exit t he =>
      have eq : p t = q t := by
        apply Classical.byContradiction
        intro bad
        exact none ⟨t,bad,.exit (by simpa [Net.parent] using he)⟩
      exact ⟨eq,fun y agree => .exit (by
        change G.head t (y t) = _
        rw [agree _ eq]; exact he)⟩
    | @step t z he _ ih =>
      have safe : ∀ y : State n, (∀ j, p j = q j → y j = q j) → y t = q t →
          Escapes (G.parent y) t := by
        intro y agree set
        exact .step (j := z) (by change G.head t (y t) = _; rw [set]; exact he) (ih.2 y agree)
      have eq : p t = q t := by
        apply Classical.byContradiction
        intro bad
        refine none ⟨t,bad,safe _ ?_ (Chain.set_self _ _ _)⟩
        intro j hj
        by_cases jt : j = t
        · subst j; exact Chain.set_self _ _ _
        · exact (Chain.set_other _ jt _).trans hj
      exact ⟨eq,fun y agree => safe y agree (agree _ eq)⟩
  exact ne (funext (fun t => (ind t (hq.2 t)).1))

/-- A simple path of valid assignments without changing any coordinate
where the two endpoints agree. The proof does not use the line axioms. -/
theorem agreementPath {p q : State n} (hp : G.Valid p) (hq : G.Valid q) :
    ∃ W : State n → Prop, (∀ y, W y → G.Valid y ∧ (∀ j, p j = q j → y j = q j)) ∧
      Hamilton W Flip p q := by
  suffices ∀ m : Nat, ∀ indices : List (Fin n), indices.length ≤ m →
      (∀ i, p i ≠ q i → i ∈ indices) →
      ∃ W : State n → Prop, (∀ y, W y → G.Valid y ∧ (∀ j, p j = q j → y j = q j)) ∧
        Hamilton W Flip p q from
    this _ (List.finRange n) (Nat.le_refl _) (fun _ _ => List.mem_finRange _)
  intro m
  induction m generalizing p with
  | zero =>
    intro indices len cover
    have eq : p = q := by
      apply funext; intro j; apply Classical.byContradiction; intro bad
      have := List.length_pos_of_mem (cover j bad)
      omega
    subst p
    exact ⟨_,by rintro _ rfl; exact ⟨hq,fun _ _ => rfl⟩,Hamilton.singleton q Flip⟩
  | succ m ih =>
    intro indices len cover
    by_cases pq : p = q
    · subst p
      exact ⟨_,by rintro _ rfl; exact ⟨hq,fun _ _ => rfl⟩,Hamilton.singleton q Flip⟩
    obtain ⟨i,ne,safe⟩ := lastDisagreement G hq pq
    let r := Chain.set p i (q i)
    have ri : r i = q i := Chain.set_self _ _ _
    have agree : ∀ j, j ≠ i → r j = p j := fun j hj => Chain.set_other _ hj _
    have hr : G.Valid r := by
      refine ⟨?_,fun t => Escapes.reroute (i := i) ?_ safe (hp.2 t)⟩
      · intro j
        by_cases ji : j = i
        · subst j; rw [ri]; exact hq.1 _
        · rw [agree _ ji]; exact hp.1 _
      · intro j hj
        change G.head j (p j) = G.head j (r j)
        rw [agree _ hj]
    obtain ⟨U,sub,path⟩ := ih hr (indices.erase i)
      (by rw [List.length_erase_of_mem (cover i ne)]; omega) (by
        intro j diff
        have ji : j ≠ i := by rintro rfl; exact diff ri
        exact (List.mem_erase_of_ne ji).mpr (cover _ ((agree j ji) ▸ diff)))
    have step : Flip p r := ⟨i,by rw [ri];exact ne,fun j hj => (agree j hj).symm⟩
    have lead := (Hamilton.singleton p Flip).join path
      (by rintro _ rfl hu; exact ne ((sub _ hu).2 i ri)) step
    refine ⟨_,?_,lead⟩
    rintro y (rfl|hy)
    · exact ⟨hp,fun _ e => e⟩
    exact ⟨(sub _ hy).1,fun j hj =>
      (sub _ hy).2 j ((agree j (by rintro rfl; exact ne hj)).trans hj)⟩

noncomputable def firstLabels (D : Line (k+1)) (x : State k) : List Nat := by
  classical
  exact (D.labels 0).filter (fun a => decide (D.Valid (addFirst a x)))

@[simp] theorem firstLabels_iff (D : Line (k+1)) (x : State k) (a : Nat) :
    a ∈ firstLabels D x ↔ D.Valid (addFirst a x) := by
  classical
  simp only [firstLabels,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by simpa using h.1 0,h⟩⟩

theorem firstLift (D : Line (k+1)) {x y : State k} {a b : Nat}
    (path : Hamilton (Sheet (D.exterior (removeFirst k)).Valid (firstLabels D))
      (StripAdj Flip) (x,a) (y,b)) :
    Hamilton D.Valid Flip (addFirst a x) (addFirst b y) := by
  apply path.map (fun z => addFirst z.2 z.1)
  · rintro ⟨x,a⟩ _ ⟨y,b⟩ _ e
    exact Prod.ext (addFirst_inj e).2 (addFirst_inj e).1
  · rintro ⟨x,a⟩ _ ⟨y,b⟩ _ h
    change (Flip x y ∧ a = b) ∨ (x = y ∧ a ≠ b) at h
    rcases h with ⟨e,rfl⟩|⟨rfl,ne⟩
    · exact rest_flip _ e
    · exact first_flip _ ne
  · intro z
    constructor
    · intro hz
      have h := (first_head_eq D (a := z 0) (z ∘ Fin.succ)).mp (by rw [addFirst_eta]; exact hz)
      exact ⟨(z ∘ Fin.succ,z 0),⟨h.1,(firstLabels_iff _ _ _).mpr
        (by rw [addFirst_eta];exact hz)⟩,addFirst_eta _⟩
    · rintro ⟨⟨w,i⟩,hw,rfl⟩
      exact (firstLabels_iff _ _ _).mp hw.2

theorem restFlip {p q : State (k+1)} (edge : Flip p q) (same : p 0 = q 0) :
    Flip (p ∘ Fin.succ) (q ∘ Fin.succ) := by
  obtain ⟨i,ne,eq⟩ := edge
  cases i using Fin.cases with
  | zero => exact (ne same).elim
  | succ i =>
    exact ⟨i,ne,fun j hj => eq j.succ (fun e => hj (Fin.succ_inj.mp e))⟩

/-- The support of a fixed first label is connected. -/
theorem firstSupport (D : Line (k+1)) {x t : State k} {a : Nat}
    (hx : D.Valid (addFirst a x)) (ht : D.Valid (addFirst a t)) :
    ∃ W : State k → Prop,
      (∀ z, W z → (D.exterior (removeFirst k)).Valid z ∧ a ∈ firstLabels D z) ∧
      Hamilton W Flip x t := by
  obtain ⟨V,sub,p⟩ := agreementPath D hx ht
  have fixed : ∀ y, V y → y 0 = a := fun y hy =>
    ((sub y hy).2 0 (by simp)).trans (addFirst_zero a t)
  let f := fun z : State (k+1) => z ∘ Fin.succ
  have eta : ∀ z, V z → addFirst a (f z) = z := by
    intro z hz
    rw [←fixed z hz];exact addFirst_eta _
  have out : Hamilton (ImageOf f V) Flip (f (addFirst a x)) (f (addFirst a t)) :=
    p.push f (fun z hz w hw eq =>
      (eta _ hz).symm.trans ((congrArg (addFirst a) eq).trans (eta _ hw)))
      (fun _ hz _ hw e => restFlip e ((fixed _ hz).trans (fixed _ hw).symm))
  have erase : ∀ u : State k, f (addFirst a u) = u := fun u =>
    funext (fun j => addFirst_succ a u j)
  rw [erase,erase] at out
  refine ⟨_,?_,out⟩
  rintro _ ⟨v,hv,rfl⟩
  have valid : D.Valid (addFirst a (f v)) := by rw [eta _ hv]; exact (sub _ hv).1
  exact ⟨((first_head_eq _ _).mp valid).1,(firstLabels_iff _ _ _).mpr valid⟩

theorem twoFirstExits (D : Line (k+1)) {l c : State (k+1)}
    (h : H k) (hl : Left D l) (hf : Forward D c) (hc : Closing D c)
    (diff : ∀ i, l i ≠ c i) {w : Nat} (hw : Exit D 0 w)
    (wl : w ≠ l 0) (wc : w ≠ c 0)
    (only : ∀ z, D.Valid z → z 0 = l 0 ∨ z 0 = w ∨ z 0 = c 0)
    {x y : State (k+1)} (hx : D.Valid x) (hy : D.Valid y)
    (cx : x 0 = c 0) (cy : y 0 = c 0) (xy : x ≠ y) :
    Hamilton D.Valid Flip l (firstBreak l c) := by
  let F := D.exterior (removeFirst k)
  have path : Hamilton F.Valid Flip (l ∘ Fin.succ) (c ∘ Fin.succ) :=
    to_full _ h (remove_first_left _ hl) (remove_first_right _ hf hc) (fun _ => diff _)
  have ll : Exit D 0 (l 0) := ⟨(hl 0).1,(hl 0).2⟩
  have both : ∀ u, F.Valid u → l 0 ∈ firstLabels D u ∧ w ∈ firstLabels D u :=
    fun u hu => ⟨(firstLabels_iff _ _ _).mpr ((first_valid _ ll _).mpr hu),
      (firstLabels_iff _ _ _).mpr ((first_valid _ hw _).mpr hu)⟩
  have erase : ∀ z : State (k+1), z 0 = c 0 → addFirst (c 0) (z ∘ Fin.succ) = z := by
    intro z eq; rw [←eq]; exact addFirst_eta _
  have vx : D.Valid (addFirst (c 0) (x ∘ Fin.succ)) := by rw [erase _ cx]; exact hx
  have vy : D.Valid (addFirst (c 0) (y ∘ Fin.succ)) := by rw [erase _ cy]; exact hy
  have conn : PathConnected (Options F.Valid (firstLabels D) (l 0) w) (StripAdj Flip) := by
    apply optionsConnected (a := x ∘ Fin.succ) Flip.symm
    intro z _ a ha al aw
    have val := (firstLabels_iff _ _ _).mp ha
    have choice := only _ val
    rw [addFirst_zero] at choice
    have ac := (choice.resolve_left al).resolve_left aw
    subst a
    exact firstSupport _ val vx
  have ne : x ∘ Fin.succ ≠ y ∘ Fin.succ := fun e =>
    xy ((erase _ cx).symm.trans ((congrArg (addFirst (c 0)) e).trans (erase _ cy)))
  have code := path.equalEndsRails Flip.symm (Ne.symm wl) both conn
    ((first_head_eq _ _).mp vx).1 ((first_head_eq _ _).mp vy).1 ne
    ⟨c 0,(firstLabels_iff _ _ _).mpr vx,Ne.symm (diff _),Ne.symm wc⟩
    ⟨c 0,(firstLabels_iff _ _ _).mpr vy,Ne.symm (diff _),Ne.symm wc⟩
  have result := firstLift D code
  have endEq : addFirst (l 0) (c ∘ Fin.succ) = firstBreak l c := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [firstBreak]
  rw [addFirst_eta,endEq] at result
  exact result

theorem twoFirstGeneral {l c : State n} (hn : 0 < n) (h : ∀ j, j < n → H j)
    (hl : Left G l) (hf : Forward G c) (hc : Closing G c) (diff : ∀ i, l i ≠ c i)
    {w : Nat} (hw : Exit G ⟨0,hn⟩ w)
    (wl : w ≠ l ⟨0,hn⟩) (wc : w ≠ c ⟨0,hn⟩)
    (only : ∀ z, G.Valid z → z ⟨0,hn⟩ = l ⟨0,hn⟩ ∨ z ⟨0,hn⟩ = w ∨ z ⟨0,hn⟩ = c ⟨0,hn⟩)
    {x y : State n} (hx : G.Valid x) (hy : G.Valid y)
    (cx : x ⟨0,hn⟩ = c ⟨0,hn⟩) (cy : y ⟨0,hn⟩ = c ⟨0,hn⟩) (xy : x ≠ y) :
    Hamilton G.Valid Flip l (firstBreak l c) := by
  cases n with
  | zero => omega
  | succ k => exact twoFirstExits _ (h k (by omega)) hl hf hc diff hw wl wc only hx hy cx cy xy

end Line

open Line
namespace ClockFrame
variable {k m : Nat} (P : ClockFrame k m) {w : Nat}

def three (w : Nat) := ∀ a ∈ P.G.labels P.root, P.G.head P.root a ≠ some P.root →
  a = P.l P.root ∨ a = P.c P.root ∨ a = w

theorem threeValid (hw : P.three w) {x : State (k+1+m)} (hx : P.G.Valid x) :
    x P.root = P.l P.root ∨ x P.root = w ∨ x P.root = P.c P.root := by
  exact (hw _ (hx.1 _) (Line.cannot_loop _ hx _)).imp_right Or.symm

theorem twoE (h : ∀ j, j ≤ k+1+m → H j)
    (labels : P.three w) (use : P.usable w) (exit : P.G.head P.root w = none) :
    P.Goal := by
  obtain ⟨sx,sb⟩ := (P.ext (h _ (by omega))).ends
  have lift : ∀ z, P.rows.Valid z → P.G.Valid (P.D.paste P.R z) := fun z hz =>
    (P.G.pasted_valid _ _ _).mpr ⟨hz,(P.prefixPath (h _ (by omega)) z).ends.2⟩
  have first : ∀ z, P.D.paste P.R z P.root = P.c P.root := by
    intro z
    change P.D.paste P.R z (P.D.lo 0) = P.C 0
    rw [P.D.paste_lo,P.R0]
  exact twoFirstGeneral P.G (by omega) (fun j hj => h j (by omega)) P.left P.forward
    P.closing P.diff ⟨use.1,exit⟩ use.2.2.1 use.2.2.2 (fun _ hz => P.threeValid labels hz)
    (lift _ sx) (lift _ sb) (first _) (first _) (fun e => P.different (P.D.paste_inj e).2)

end ClockFrame
end Pivot
