module
public import Pivot.Chain.Tail

/-! # One-ended lines and a prescribed closing step

With no exit away from the first position, every row has the same clique
of true exits at that position. Otherwise promote the initial interval
through an exit, and use shorter listings on the exterior. The final row
of a closing line has two possible entries; one of them requires a
second contraction.
-/
@[expose] public section
namespace Pivot.Line

variable {k m n : Nat} {l r : State (k+m)}

private theorem reaches_sink {V : Type} {p : V → Option V} {i : V}
    (h : Escapes p i) : ∃ j, p j = none := by
  induction h with
  | exit e => exact ⟨_,e⟩
  | step _ _ ih => exact ih

def onlyFirst (G : Line n) : Prop :=
  ∀ i : Fin n, ∀ a, Exit G i a → i.val = 0

def trueFirst (G : Line (1+m)) (x : State 1) : Prop :=
  Exit G ((0 : Fin 1).castAdd m) (x 0)

theorem firstRow (G : Line (1+m)) (no : onlyFirst G)
    {y : State m} (hy : (G.exterior (interval 1 m)).Valid y) (x : State 1) :
    (G.interior (interval 1 m) y).Valid x ↔ trueFirst G x := by
  constructor
  · intro h
    have full := (G.pasted_valid _ _ _).mpr ⟨hy,h⟩
    obtain ⟨j,hj⟩ := reaches_sink (full.2 ((0 : Fin 1).castAdd m))
    have ex : Exit G j ((interval 1 m).paste x y j) := ⟨full.1 j,hj⟩
    have e : j = (interval 1 m).lo 0 := Fin.ext (no j _ ex)
    rw [e,Split.paste_lo] at ex
    exact ex
  · intro hx
    constructor
    · intro i; have : i = 0 := by omega
      subst i; exact hx.1
    · intro i; have : i = 0 := by omega
      subst i; apply Escapes.exit
      change (interval 1 m).resolve _ (G.head ((0 : Fin 1).castAdd m) (x 0)) = none
      rw [hx.2,Split.resolve_none]

theorem firstPath (G : Line (1+m)) (l : State (1+m)) (hl : Left G l) :
    ∃ t, trueFirst G t ∧ Hamilton (trueFirst G) Flip (l ∘ Fin.castAdd m) t := by
  let i := (0 : Fin 1).castAdd m
  let s : State 1 := l ∘ Fin.castAdd m
  have hs : trueFirst G s := ⟨(hl i).1, (hl i).2.trans (by simp [leftHead,i])⟩
  by_cases h : ∃ t, trueFirst G t ∧ s 0 ≠ t 0
  · obtain ⟨t,ht,ne⟩ := h
    obtain ⟨X,_,mem⟩ := nodupSelect (G.labels i) (fun a => G.head i a = none)
    have hp := clique X ((mem _).mpr hs) ((mem _).mpr ht) ne
    let f : Nat → State 1 := fun a _ => a
    have rep : ∀ z : State 1, f (z 0) = z := by
      intro z; funext j; have : j = 0 := by omega
      subst j; rfl
    refine ⟨t,ht,?_⟩
    have path : Hamilton (trueFirst G) Flip (f (s 0)) (f (t 0)) := by
      apply hp.map f
      · intro a _ b _ e; exact congrFun e 0
      · intro a _ b _ e; exact ⟨0,e,fun j hj => by omega⟩
      · intro z
        constructor
        · intro hz; exact ⟨z 0, (mem _).mpr hz,rep z⟩
        · rintro ⟨a,ha,rfl⟩; exact (mem a).mp ha
    rw [rep,rep] at path
    exact path
  · refine ⟨s,hs,(Hamilton.singleton s _).congr ?_⟩
    intro x
    constructor
    · rintro rfl; exact hs
    · intro hx; funext j
      have : j = 0 := by omega
      subst j
      exact (Classical.byContradiction (fun he => h ⟨x,hx,he⟩) : s 0 = x 0).symm

private theorem firstLift (G : Line (1+m)) (l : State (1+m)) (hl : Left G l)
    (no : onlyFirst G) {t : State m}
    (out : Hamilton (G.exterior (interval 1 m)).Valid Flip (l ∘ Fin.natAdd 1) t) :
    ∃ w, trueFirst G w ∧ Hamilton G.Valid Flip l ((interval 1 m).paste w t) := by
  obtain ⟨u,hu,p⟩ := firstPath G l hl
  obtain ⟨w,hw,full⟩ := G.snake (interval 1 m) out
    (fun y hy => p.congr (fun x => (firstRow G no hy x).symm))
  rw [show (interval 1 m).paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd 1) = l from
    (interval 1 m).paste_eta l] at full
  refine ⟨w,?_,full⟩
  rcases hw with rfl | rfl
  · exact ⟨(hl _).1, (hl _).2.trans (by simp [leftHead])⟩
  · exact hu

theorem findCut (G : Line n) (h : ¬onlyFirst G) :
    ∃ k, ∃ _hk : 1 < k, ∃ hk : k ≤ n, ∃ a,
      Exit G ⟨k-1,by omega⟩ a := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro i a ex
  by_cases hi : i.val = 0
  · exact hi
  · exact False.elim (hn ⟨i.val+1,by omega,i.isLt,a,ex⟩)

theorem prefixLists (G : Line (k+m)) {l r : State (k+m)}
    (hl : Left G l) (hr : Forward G r) (hk : 1 < k) {a}
    (ha : Exit G ((lastPos k (by omega)).castAdd m) a) (h : H k) (y : State m) :
    Hamilton (G.interior (interval k m) y).Valid Flip (l ∘ Fin.castAdd m)
      (turn (k := k) (m := m) r a) :=
  full _ h hk (int_left G hl y) (int_right_exit G hr (by omega) ha y)

/-- A one-ended path from the all-left assignment, conditional only on
the full-line result in this and smaller sizes. -/
theorem oneEndedA (h : ∀ j, j ≤ n → H j) : A n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G l r hl hr
    by_cases zn : n = 0
    · subst n
      exact ⟨r,to_full G (h 0 (by omega)) hl (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)⟩
    by_cases no : onlyFirst G
    · obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      subst n
      obtain ⟨t,p⟩ := ih m (by omega) (fun j hj => h j (by omega)) _ _ _
        (ext_left G hl) (ext_forward G hr)
      obtain ⟨w,_,q⟩ := firstLift G l hl no p
      exact ⟨_,q⟩
    · obtain ⟨k,hk,hkn,a,ha⟩ := findCut G no
      obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hkn
      subst n
      obtain ⟨t,p⟩ := ih m (by omega) (fun j hj => h j (by omega)) _ _ _
        (ext_left (k := k) (m := m) G hl) (ext_forward G hr)
      obtain ⟨w,_,q⟩ := G.snake (interval k m) p
        (fun y _ => prefixLists G hl hr hk ha (h k hkn) y)
      rw [show (interval k m).paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd k) = l from
        (interval k m).paste_eta l] at q
      exact ⟨_,q⟩

/-- If every frozen vertex points clockwise to the first vertex, a
projected exit can only come from a genuine exit. -/
theorem lift_break (G : Line (k+m)) {r : State (k+m)}
    (hr : Forward G r) (hc : Closing G r) {w : State k}
    (br : Break (G.interior (interval k m) (r ∘ Fin.natAdd k))
      (r ∘ Fin.castAdd m) w) :
    Break G r ((interval k m).paste w (r ∘ Fin.natAdd k)) := by
  obtain ⟨i,⟨mem,head⟩,rest⟩ := br
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨(interval k m).lo i,?_,?_⟩
  · rw [Split.paste_lo]
    refine ⟨mem,?_⟩
    change (interval k m).resolve _ (G.head ((interval k m).lo i) (w i)) = none at head
    rw [final_projection G hr (final_closing G hc hk)] at head
    cases e : G.head ((interval k m).lo i) (w i) with
    | none => rfl
    | some v =>
      rw [e,Option.bind_some] at head
      cases v using Fin.addCases with
      | left j => rw [Fin.addCases_left] at head; contradiction
      | right j => rw [Fin.addCases_right] at head; contradiction
  · intro j hj
    rcases (interval k m).onto j with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · rw [Split.paste_lo]
      exact rest _ (fun e => hj (congrArg (interval k m).lo e))
    · rw [Split.paste_hi]; rfl

private theorem stripped (G : Line n) (h : H n) (hn : 1 < n)
    {l t : State n} (hl : Left G l) (ht : Right G t) (i : Fin n) (a : Nat)
    (neL : l i ≠ a) (neT : t i ≠ a) :
    Hamilton (fun x => G.Valid x ∧ x i ≠ a) Flip t l := by
  have ne : ∀ j, l j ≠ t j := by
    intro j e
    have eq := (hl j).2
    rw [e,(ht j).2] at eq
    exact left_right_ne hn eq.symm
  let C : Chain n := ⟨G.labels,G.head,l,t,fun j => (hl j).1,fun j => (ht j).1,
    ne,fun j => (hl j).2,fun j => (ht j).2⟩
  have p := h (C.erase i a (Ne.symm neL) (Ne.symm neT))
  exact (p.rev Flip.symm).congr (fun x => C.valid_erase x)

private theorem fixedSheet (G : Line (k+1)) {l r : State (k+1)}
    (hk : 0 < k) (hl : Left G l) (hr : Forward G r) (hc : Closing G r)
    (ne : ∀ i, l i ≠ r i) (small : B k) :
    let D := interval k 1
    let y := r ∘ Fin.natAdd k
    ∃ z, Break G r z ∧ Hamilton (fun x => G.Valid x ∧ x (Fin.last k) = r (Fin.last k))
      Flip (D.paste (l ∘ Fin.castAdd 1) y) z := by
  let D := interval k 1
  let y := r ∘ Fin.natAdd k
  let P := G.interior D y
  have hOut : (G.exterior D).Valid y := by
    have hp := ext_final G hr (final_closing G hc hk)
    apply valid_left
    intro j
    have e : j = 0 := by omega
    subst j
    exact ⟨(hp _).1,(hp _).2.trans rfl⟩
  obtain ⟨w,br,p⟩ := small P _ _ (int_left G hl y) (int_forward G hr y)
    (int_close_final G hr hc (by omega) hk) (fun i => ne _)
  refine ⟨D.paste w y,lift_break G hr hc br,?_⟩
  have q := D.row_path (F := fun t => (G.interior D t).Valid) (y := y) p
  apply q.congr
  intro x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(G.pasted_valid D u y).mpr ⟨hOut,hu⟩,D.paste_hi _ _ 0⟩
  · rintro ⟨hx,e⟩
    have same : x ∘ D.hi = y := by
      funext j
      have ej : j = 0 := by omega
      subst j
      exact e
    have he : D.paste (x ∘ D.lo) y = x := by rw [← same,D.paste_eta]
    exact ⟨x ∘ D.lo,((G.pasted_valid D _ _).mp (he.symm ▸ hx : G.Valid (D.paste (x ∘ D.lo) y))).2,he⟩

/-- Traverse the nonclosing sheet backwards, then change just the last
coordinate and use the contracted line. -/
theorem enteringRight (G : Line n) {l r t : State n}
    (hn : 1 < n) (hl : Left G l) (hr : Forward G r) (hc : Closing G r)
    (ht : Right G t) (ne : ∀ i, l i ≠ r i) (h : H n)
    (small : ∀ j, 0 < j → j < n → B j) :
    ∃ w, Break G r w ∧ Hamilton G.Valid Flip t w := by
  cases n with
  | zero => omega
  | succ k =>
    let i := Fin.last k
    have hne : t i ≠ r i := by
      intro e
      have eq := (ht i).2
      rw [e,(hc i rfl).2] at eq
      simp [rightHead,i] at eq
    have p := stripped G h hn hl ht i (r i) (ne i) hne
    obtain ⟨z,b,q⟩ := fixedSheet G (by omega) hl hr hc ne (small k (by omega) (by omega))
    let D := interval k 1
    have edge : Flip l (D.paste (l ∘ Fin.castAdd 1) (r ∘ Fin.natAdd k)) := by
      rw [show D.paste (l ∘ Fin.castAdd 1) (r ∘ Fin.natAdd k) =
          D.paste (l ∘ D.lo) (r ∘ D.hi) from rfl]
      have f := D.flip_hi (l ∘ D.lo) (y := l ∘ D.hi) (y' := r ∘ D.hi)
        ⟨0,ne _,fun j hj => by omega⟩
      rw [D.paste_eta] at f
      exact f
    refine ⟨z,b,(p.join q (fun _ hp hq => hp.2 hq.2) edge).congr ?_⟩
    intro x
    change (G.Valid x ∧ x i ≠ r i) ∨ (G.Valid x ∧ x i = r i) ↔ G.Valid x
    simp [← and_or_left]
    exact fun _ => (Classical.em _).symm

private theorem prefixEnding (G : Line (k+m)) {l r : State (k+m)}
    (hl : Left G l) (hr : Forward G r) (hc : Closing G r)
    (ne : ∀ i, l i ≠ r i) (hk : 1 < k) (hm : 0 < m) {a}
    (ha : Exit G ((lastPos k (by omega)).castAdd m) a) (h : H k) (outH : H m)
    (small : ∀ j, 0 < j → j < k → B j) :
    ∃ w, Break G r w ∧ Hamilton G.Valid Flip l w := by
  let D := interval k m
  let y := r ∘ Fin.natAdd k
  let P := G.interior D y
  let u := r ∘ Fin.castAdd m
  let t := turn (k := k) (m := m) r a
  have o := to_full (G.exterior D) outH (ext_left G hl)
    (ext_final G hr (final_closing G hc (by omega))) (fun i => ne _)
  have bt : Break P u t := by
    let i := lastPos k (by omega)
    have hi : i.val+1 = k := lastPos_spec _
    refine ⟨i,?_,?_⟩
    · have rt := int_right_exit G hr (by omega) ha y i
      exact ⟨rt.1,rt.2.trans (by simp [rightHead,hi])⟩
    · intro j hj
      have notLast : ¬j.val + 1 = k := fun e => hj ((lastPos_unique _).mp e)
      simp [u,t,turn,notLast]
  have right := enteringRight P hk (int_left G hl y) (int_forward G hr y)
    (int_close_final G hr hc hm (by omega)) (int_right_exit G hr (by omega) ha y)
    (fun i => ne _) h small
  obtain ⟨w,br,p⟩ := G.weave D (T := Break P u) o
    (fun z _ _ => prefixLists G hl hr hk ha h z)
    ⟨t,bt,prefixLists G hl hr hk ha h y⟩ right
  rw [show D.paste (l ∘ Fin.castAdd m) (l ∘ Fin.natAdd k) = l from D.paste_eta l] at p
  exact ⟨_,lift_break G hr hc br,p⟩

private theorem endpointExit (G : Line n) {l r : State n}
    (hl : Left G l) (hr : Forward G r) (hn : 1 < n) {a}
    (ha : Exit G (lastPos n (by omega)) a) (h : H n) :
    ∃ w, Break G r w ∧ Hamilton G.Valid Flip l w := by
  let i := lastPos n (by omega)
  let w := Chain.set r i a
  have he : w i = a := Chain.set_self _ _ _
  have other : ∀ j, j ≠ i → w j = r j := fun _ hj => Chain.set_other _ hj _
  refine ⟨w,⟨i,by rw [he]; exact ha,other⟩,full G h hn hl ?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    rw [he]
    exact ⟨ha.1,ha.2.trans (by simp [rightHead,show i.val + 1 = n from lastPos_spec _])⟩
  · rw [other j hj]
    have : ¬j.val + 1 = n := fun e => hj ((lastPos_unique _).mp e)
    exact hr j (by omega)

/-- On a closing line the last assignment is clockwise, except for a
single genuine exit. No particular position of that exit is prescribed. -/
theorem oneEndedB (hn : 0 < n) (h : ∀ j, j ≤ n → H j) : B n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G l r hl hr hc ne
    by_cases no : onlyFirst G
    · obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ n)
      subst n
      let D := interval 1 m
      have o := to_full (G.exterior D) (h m (by omega)) (ext_left G hl)
        (ext_final G hr (final_closing G hc (by omega))) (fun i => ne _)
      obtain ⟨w,hw,p⟩ := firstLift G l hl no o
      refine ⟨_,⟨D.lo 0,?_,?_⟩,p⟩
      · change Exit G (D.lo 0) (D.paste w (r ∘ D.hi) (D.lo 0))
        rw [Split.paste_lo]
        exact hw
      · intro j hj
        rcases D.onto j with ⟨i,rfl⟩ | ⟨a,rfl⟩
        · exact False.elim (hj (congrArg D.lo (by omega)))
        · exact D.paste_hi _ _ _
    · obtain ⟨k,hk,hkn,a,ha⟩ := findCut G no
      obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le hkn
      subst n
      by_cases hm : m = 0
      · subst m; exact endpointExit G hl hr hk ha (h k hkn)
      · exact prefixEnding G hl hr hc ne hk (by omega) ha (h k hkn) (h m (by omega))
          (fun j hj hjk => ih j (by omega) hj (fun t ht => h t (by omega)))

end Pivot.Line
