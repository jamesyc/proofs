module
public import Pivot.Local.Bookend

/-!
# Arbitrary starts in a two-rail strip

Only the graph induced on the optional vertices has to be connected.
There is no ordering hypothesis on the additional labels in the rows.
-/
@[expose] public section
namespace Pivot
variable {α β : Type} {S T : α → Prop} {R : α → α → Prop}
    {u v w x y : α} {X : α → List β} {i j d : β}

theorem PathConnected.congr (h : PathConnected S R) (eq : ∀ x, S x ↔ T x) :
    PathConnected T R := by
  intro x hx y hy
  obtain ⟨A,sub,p⟩ := h x ((eq x).mpr hx) y ((eq y).mpr hy)
  exact ⟨A,fun z hz => (eq z).mp (sub z hz),p⟩

/-- Whenever there is an active row there is a different active row. -/
def PluralOptions (S : α → Prop) (X : α → List β) (i j : β) : Prop :=
  ∀ x, S x → Active X i j x → ∃ y, S y ∧ Active X i j y ∧ y ≠ x

theorem PluralOptions.restrict (h : PluralOptions S X i j)
    (keep : ∀ x, T x → S x) (live : ∀ x, S x → Active X i j x → T x) :
    PluralOptions T X i j := by
  intro x hx ax
  obtain ⟨y,hy,ay,ne⟩ := h x (keep _ hx) ax
  exact ⟨y,live y hy ay,ay,ne⟩

theorem optionsRestrict (h : PathConnected (Options S X i j) (StripAdj R))
    (keep : ∀ x, T x → S x) (live : ∀ x, S x → Active X i j x → T x) :
    PathConnected (Options T X i j) (StripAdj R) := by
  refine h.congr fun z => ⟨fun hz => ⟨⟨live z.1 hz.1.1 ⟨_,hz.1.2,hz.2⟩,hz.1.2⟩,hz.2⟩,
    fun hz => ⟨⟨keep z.1 hz.1.1,hz.1.2⟩,hz.2⟩⟩

/-- The two rails alone span the sheet if there is no active row. -/
theorem Hamilton.noOptions (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x) (none : ¬ HasActive S X i j) :
    Hamilton (Sheet S X) (StripAdj R) (u,i) (u,j) := by
  apply (h.pairPerimeter sym ne).congr
  intro z
  constructor
  · rintro ⟨hx,e|e⟩
    · exact ⟨hx,by rw [e]; exact (both _ hx).1⟩
    · exact ⟨hx,by rw [e]; exact (both _ hx).2⟩
  · intro hz
    exact ⟨hz.1,Classical.byContradiction (fun bad =>
      none ⟨_,hz.1,_,hz.2,fun e => bad (.inl e),fun e => bad (.inr e)⟩)⟩

/-- With options both at the first row and in the tail, reserve an optional
path from the tail back to the first row. The remaining labels at the
first row can then be ordered with the prescribed final label. -/
private theorem firstLiveRails (nx : ¬ T x) (edge : R x y) (tail : Hamilton T R y v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ w, w = x ∨ T w → i ∈ X w ∧ j ∈ X w)
    (conn : PathConnected (Options (fun w => w = x ∨ T w) X i j) (StripAdj R))
    (ax : Active X i j x) (later : HasActive T X i j) :
    Hamilton (Sheet (fun w => w = x ∨ T w) X) (StripAdj R) (x,i) (x,j) := by
  obtain ⟨k,hk,ak,bk⟩ := tail.bookend sym ne (fun w hw => both w (.inr hw))
  obtain ⟨c,hc,ci,cj⟩ := ak later
  obtain ⟨d,hd,di,dj⟩ := ax
  obtain ⟨W,sub,p⟩ := conn (k,c) ⟨⟨.inr hk,hc⟩,ci,cj⟩ (x,d) ⟨⟨.inl rfl,hd⟩,di,dj⟩
  obtain ⟨b,q⟩ := bk W (fun t ht => (sub t ht).2)
  have mid := q.join p (fun _ a => a.2) (q.linkReservation p.ends.1)
  have mn : ∀ z, z = (x,i) → (Sheet T X z ∧ ¬ W z) ∨ W z → False := by
    rintro _ rfl (h | h)
    · exact nx h.1.1
    · exact (sub _ h).2.1 rfl
  have start := (Hamilton.singleton (x,i) (StripAdj R)).join mid mn (.inl ⟨edge,rfl⟩)
  obtain ⟨Z,_,em⟩ := nodupSelect (X x) (fun b => b ≠ i ∧ ¬ W (x,b))
  have hj := (both x (.inl rfl)).2
  have hi := (both x (.inl rfl)).1
  obtain ⟨e,he,r⟩ := cliqueFrom Z ((em j).mpr ⟨hj,Ne.symm ne,fun hw => (sub _ hw).2.2 rfl⟩)
  have last := (r.rev (fun h => Ne.symm h)).atPosition x R
  have de : d ≠ e := by
    intro h
    subst e
    exact ((em _).mp he).2.2 p.ends.2
  refine (start.join last ?_ (.inr ⟨rfl,de⟩)).congr ?_
  · rintro ⟨z,a⟩ (h | h | h) ⟨ez,ha⟩
    · cases h
      exact ((em _).mp ha).2.1 rfl
    · change z = x at ez
      subst z
      exact nx h.1.1
    · change z = x at ez
      subst z
      exact ((em _).mp ha).2.2 h
  · rintro ⟨z,a⟩
    change ((z,a) = (x,i) ∨ ((T z ∧ a ∈ X z) ∧ ¬ W (z,a)) ∨ W (z,a)) ∨
      (z = x ∧ a ∈ Z) ↔ (z = x ∨ T z) ∧ a ∈ X z
    rw [em]
    constructor
    · rintro ((h | h | h) | ⟨rfl,h,_,_⟩)
      · cases h; exact ⟨.inl rfl,hi⟩
      · exact ⟨.inr h.1.1,h.1.2⟩
      · exact (sub _ h).1
      · exact ⟨.inl rfl,h⟩
    · rintro ⟨hz,ha⟩
      by_cases hw : W (z,a)
      · exact .inl (.inr (.inr hw))
      rcases hz with rfl | hz
      · by_cases ai : a = i
        · exact .inl (.inl (Prod.ext rfl ai))
        · exact .inr ⟨rfl,ha,ai,hw⟩
      · exact .inl (.inr (.inl ⟨⟨hz,ha⟩,hw⟩))

/-- A return to the starting row, with both universal labels prescribed.
No common row for the optional labels is assumed. -/
theorem Hamilton.returnRails (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    (many : PluralOptions S X i j) :
    Hamilton (Sheet S X) (StripAdj R) (u,i) (u,j) := by
  refine h.inductRows (fun A a _ =>
    (∀ x, A x → i ∈ X x ∧ j ∈ X x) →
    PathConnected (Options A X i j) (StripAdj R) → PluralOptions A X i j →
    Hamilton (Sheet A X) (StripAdj R) (a,i) (a,j)) ?_ ?_ both conn many
  · intro x labels _ _
    obtain ⟨hi,hj⟩ := labels x rfl
    apply ((clique (X x) hi hj ne).atPosition x R).congr
    intro z
    exact and_congr_right (fun e => by change z.1 = x at e; rw [e])
  · intro x y z A nx edge tail ih labels connected plural
    by_cases live : Active X i j x
    · obtain ⟨w,hw,aw,wx⟩ := plural x (.inl rfl) live
      exact firstLiveRails nx edge tail sym ne labels connected live
        ⟨_,hw.resolve_left wx,aw⟩
    have keep : ∀ w, A w → w = x ∨ A w := fun _ hw => .inr hw
    have rest : ∀ w, w = x ∨ A w → Active X i j w → A w := by
      rintro w (rfl | ha) aw
      · exact (live aw).elim
      · exact ha
    have p := ih (fun w hw => labels w (.inr hw)) (optionsRestrict connected keep rest)
      (plural.restrict keep rest)
    have q := (Hamilton.singleton (x,i) (StripAdj R)).join p
      (by rintro _ rfl a; exact nx a.1) (.inl ⟨edge,rfl⟩)
    refine (q.join (Hamilton.singleton (x,j) (StripAdj R)) ?_
      (.inl ⟨sym edge,rfl⟩)).congr ?_
    · rintro _ (e | a) rfl
      · exact ne (congrArg Prod.snd e.symm)
      · exact nx a.1
    · rintro ⟨t,c⟩
      change ((t,c) = (x,i) ∨ (A t ∧ c ∈ X t)) ∨ (t,c) = (x,j) ↔
        (t = x ∨ A t) ∧ c ∈ X t
      by_cases e : t = x
      · subst t
        obtain ⟨hi,hj⟩ := labels x (.inl rfl)
        simp only [Prod.mk.injEq, true_and, nx, false_and, or_false]
        exact ⟨fun a => a.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj),
          fun hc => Classical.byContradiction (fun bad =>
            live ⟨c,hc,fun e => bad (.inl e),fun e => bad (.inr e)⟩)⟩
      · simp [e]

/-- Separate the prescribed starting row from the initial part of a row
order. Active rows occur on each side of the separating edge. -/
private theorem bridgeRails {p : α} {L U : α → Prop}
    (left : Hamilton L R u p) (right : Hamilton U R w v)
    (dis : ∀ x, L x → U x → False) (em : ∀ x, L x ∨ U x ↔ S x)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    (al : HasActive L X i j) (ar : HasActive U X i j) :
    Hamilton (Sheet S X) (StripAdj R) (w,i) (u,i) := by
  obtain ⟨k,hk,ak,bk⟩ := right.bookend sym ne (fun x hx => both x ((em x).mp (.inr hx)))
  obtain ⟨l,hl,al',bl⟩ := left.bookend sym ne (fun x hx => both x ((em x).mp (.inl hx)))
  obtain ⟨a,ha,ai,aj⟩ := ak ar
  obtain ⟨b,hb,bi,bj⟩ := al' al
  obtain ⟨W,sub,t⟩ := conn (k,a) ⟨⟨(em k).mp (.inr hk),ha⟩,ai,aj⟩
    (l,b) ⟨⟨(em l).mp (.inl hl),hb⟩,bi,bj⟩
  obtain ⟨_,q⟩ := bk W (fun z hz => (sub z hz).2)
  obtain ⟨_,r⟩ := bl W (fun z hz => (sub z hz).2)
  have mid := q.join t (fun _ a => a.2) (q.linkReservation t.ends.1)
  have out := mid.join (r.rev (fun h => StripAdj.symmOf sym h))
    (fun z h hz => h.elim (fun a => dis _ hz.1.1 a.1.1) hz.2)
    (StripAdj.symmOf sym (r.linkReservation t.ends.2))
  apply out.congr
  intro z
  constructor
  · rintro ((h | h) | h)
    · exact ⟨(em _).mp (.inr h.1.1),h.1.2⟩
    · exact (sub _ h).1
    · exact ⟨(em _).mp (.inl h.1.1),h.1.2⟩
  · intro hz
    by_cases hw : W z
    · exact .inl (.inr hw)
    rcases (em _).mpr hz.1 with hl | hr
    · exact .inr ⟨⟨hl,hz.2⟩,hw⟩
    · exact .inl (.inl ⟨⟨hr,hz.2⟩,hw⟩)

/-- Arbitrary starting row; the last label is free. The two sufficient
hypotheses cover the one-way jump and the clockwise-prefix applications. -/
theorem Hamilton.arbitraryRails (h : Hamilton S R u v) (hw : S w)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (conn : PathConnected (Options S X i j) (StripAdj R))
    (rows : PluralOptions S X i j ∨ Active X i j u) :
    ∃ b, Hamilton (Sheet S X) (StripAdj R) (w,i) (u,b) := by
  by_cases uw : u = w
  · subst w
    rcases rows with plural | ⟨a,ha,ai,aj⟩
    · exact ⟨j,h.returnRails sym ne both conn plural⟩
    · exact ⟨a,h.toOption sym ne both conn ⟨⟨h.ends.1,ha⟩,ai,aj⟩⟩
  obtain ⟨p,L,U,left,right,dis,em,edge⟩ := h.cutBefore hw uw
  have ul : ∀ x, U x → S x := fun x hx => (em x).mp (.inr hx)
  have labels : ∀ x, U x → i ∈ X x ∧ j ∈ X x := fun x hx => both x (ul _ hx)
  by_cases split : HasActive L X i j ∧ HasActive U X i j
  · exact ⟨i,bridgeRails left right dis em sym ne both conn split.1 split.2⟩
  have out : Hamilton (Sheet U X) (StripAdj R) (w,i) (w,j) := by
    by_cases ar : HasActive U X i j
    · have al : ¬HasActive L X i j := fun hl => split ⟨hl,ar⟩
      have live : ∀ x, S x → Active X i j x → U x :=
        fun x hx ax => ((em x).mpr hx).resolve_left (fun hl => al ⟨_,hl,ax⟩)
      have plural := rows.resolve_right (fun act => al ⟨u,left.ends.1,act⟩)
      exact right.returnRails sym ne labels (optionsRestrict conn ul live)
        (plural.restrict ul live)
    · exact right.noOptions sym ne labels ar
  obtain ⟨b,_,back⟩ := (left.rev sym).flexibleSnake X (Ne.symm ne)
    (fun x hx => (both x ((em x).mp (.inl hx))).symm)
  refine ⟨b,(out.join back (fun _ a b => dis _ b.1 a.1) (.inl ⟨sym edge,rfl⟩)).congr ?_⟩
  intro z
  exact or_and_right.symm.trans (and_congr_left (fun _ => or_comm.trans (em z.1)))

/-- With every extra label supported along a path to the first row there
is no restriction at all on the starting row. -/
theorem Hamilton.arbitraryAnchored (h : Hamilton S R u v) (hw : S w)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (reach : ∀ x, S x → ∀ k ∈ X x, k ≠ i → k ≠ j →
      ∃ W : α → Prop, (∀ y, W y → S y ∧ k ∈ X y) ∧ Hamilton W R x u) :
    ∃ b, Hamilton (Sheet S X) (StripAdj R) (w,i) (u,b) := by
  apply h.arbitraryRails hw sym ne both (optionsConnected sym reach)
  by_cases active : HasActive S X i j
  · obtain ⟨x,hx,k,hk,ki,kj⟩ := active
    obtain ⟨_,sub,p⟩ := reach x hx k hk ki kj
    exact .inr ⟨k,(sub u p.ends.2).2,ki,kj⟩
  · exact .inl (fun x hx ax => (active ⟨x,hx,ax⟩).elim)

/-- Orient the given path so that one specified vertex precedes another,
and cut just before the latter vertex. -/
theorem Hamilton.separate {k : α} (h : Hamilton S R u v) (hk : S k) (hw : S w)
    (ne : k ≠ w) (sym : ∀ {x y}, R x y → R y x) :
    ∃ (a b p : α) (L U : α → Prop), ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
      Hamilton L R a p ∧ Hamilton U R w b ∧ (∀ x, L x → U x → False) ∧
      (∀ x, L x ∨ U x ↔ S x) ∧ L k ∧ R p w := by
  by_cases e : u = w
  · subst w
    have uv : u ≠ v := by
      rintro rfl
      exact ne (h.sole k hk)
    obtain ⟨p,edge,tail⟩ := h.uncons uv
    exact ⟨v,u,p,_,_,.inr ⟨rfl,rfl⟩,tail.rev sym,Hamilton.singleton u R,
      fun _ a => a.2,fun x =>
        ⟨fun a => a.elim And.left (fun e => e.symm ▸ hw),fun a =>
          (Classical.em (x = u)).elim Or.inr (fun neq => .inl ⟨a,neq⟩)⟩,⟨hk,ne⟩,sym edge⟩
  obtain ⟨p,L,U,left,right,ds,em,edge⟩ := h.cutBefore hw e
  rcases (em k).mpr hk with a | a
  · exact ⟨u,v,p,L,U,.inl ⟨rfl,rfl⟩,left,right,ds,em,a,edge⟩
  have wv : w ≠ v := by
    rintro rfl
    exact ne (right.sole k a)
  obtain ⟨z,ez,tail⟩ := right.uncons wv
  have pre := left.join (Hamilton.singleton w R) (fun _ hl eq =>
    ds _ hl (eq.symm ▸ right.ends.1)) edge
  refine ⟨v,u,z,_,_,.inr ⟨rfl,rfl⟩,tail.rev sym,pre.rev sym,?_,?_,⟨a,ne⟩,sym ez⟩
  · intro t ht h'
    exact h'.elim (fun l => ds _ l ht.1) ht.2
  · intro t
    rw [← em]
    constructor
    · rintro (b | l | e')
      · exact .inr b.1
      · exact .inl l
      · exact .inr (e'.symm ▸ right.ends.1)
    · rintro (l | r)
      · exact .inr (.inl l)
      · exact (Classical.em (t = w)).elim (fun h => .inr (.inr h)) (fun h => .inl ⟨r,h⟩)

/-- A prescribed optional label in the sole active row can be left until
last when starting at the initial row. -/
private theorem finishSingle {k : α} (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (target : Options S X i j (k,d))
    (sole : ∀ x, S x → Active X i j x → x = k) :
    Hamilton (Sheet S X) (StripAdj R) (u,i) (k,d) := by
  obtain ⟨l,hl,al,book⟩ := h.bookend sym ne both
  have eq := sole l hl (al ⟨k,target.1.1,d,target.1.2,target.2⟩)
  subst l
  obtain ⟨b,path⟩ := book (fun z => z = (k,d)) (by rintro _ rfl; exact target.2)
  have out := path.join (Hamilton.singleton (k,d) (StripAdj R))
    (fun _ a => a.2) (path.linkReservation rfl)
  apply out.congr
  intro z
  exact ⟨fun h => h.elim And.left (fun e => e.symm ▸ target.1),
    fun hz => (Classical.em (z = (k,d))).elim Or.inr (fun e => .inl ⟨hz,e⟩)⟩

/-- The exceptional one-active-row traversal, with a prescribed option
at the finish. The start is either on a different row or at a list end. -/
theorem Hamilton.singleOption {k : α} (h : Hamilton S R u v) (hw : S w)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (target : Options S X i j (k,d))
    (sole : ∀ x, S x → Active X i j x → x = k)
    (start : k ≠ w ∨ w = u ∨ w = v) :
    Hamilton (Sheet S X) (StripAdj R) (w,i) (k,d) := by
  rcases start with kw | rfl | rfl
  · obtain ⟨a,b,p,L,U,_,left,right,ds,em,lk,edge⟩ := h.separate target.1.1 hw kw sym
    have first := right.noOptions sym ne (fun t ht => both t ((em _).mp (.inr ht))) (by
      rintro ⟨t,ht,act⟩
      have et := sole t ((em _).mp (.inr ht)) act
      subst t
      exact ds k lk ht)
    have last := finishSingle (k := k) (d := d) (left.rev sym) sym (Ne.symm ne)
      (fun t ht => (both t ((em _).mp (.inl ht))).symm) ⟨⟨lk,target.1.2⟩,target.2.symm⟩
      (fun t ht at' => sole t ((em _).mp (.inl ht)) at'.swap)
    refine (first.join last (fun _ hr hl => ds _ hl.1 hr.1) (.inl ⟨sym edge,rfl⟩)).congr ?_
    intro z
    exact or_and_right.symm.trans (and_congr_left (fun _ => or_comm.trans (em z.1)))
  · exact finishSingle h sym ne both target sole
  · exact finishSingle (h.rev sym) sym ne both target sole

end Pivot
