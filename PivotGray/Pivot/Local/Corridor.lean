module
public import Pivot.Local.Triangle

/-!
# A circular corridor of triangles and ordinary rungs

A corridor is specified by two paths in the position graph and their
closing edges. Positions need not be natural numbers. Extra matching edges
in the position graph are harmless.
-/

@[expose] public section
namespace Pivot

variable {α : Type} {S : α → Prop} {R : α → α → Prop} {a b x : α}

theorem Hamilton.rotateFrom (h : Hamilton S R a b) (close : R b a) (hx : S x) :
    ∃ y, Hamilton S R x y ∧ R y x := by
  by_cases ax : a = x
  · subst x; exact ⟨b,h,close⟩
  obtain ⟨p,m⟩ := h.cutBefore hx ax
  have path := m.rotate close
  obtain ⟨_,_,_,_,_,_,edge⟩ := m
  exact ⟨p,path,edge⟩

namespace Corridor
inductive Letter where
  | X | A | P
  deriving DecidableEq, Repr

open Letter

def Rail (z : Letter) : Prop := z = X ∨ z = A

def all : List Letter := [X,A,P]
def pair : List Letter := [X,A]

theorem mem_all (k : Letter) : k ∈ all := by cases k <;> simp [all]
theorem mem_pair (k : Letter) : k ∈ pair ↔ Rail k := by simp [pair,Rail]
theorem many : ThreeLabels all :=
  ⟨X,A,P,mem_all _,mem_all _,mem_all _,by decide,by decide,by decide⟩

def Full (S : α → Prop) (z : α × Letter) : Prop := S z.1
def Plain (S : α → Prop) (z : α × Letter) : Prop := S z.1 ∧ Rail z.2
def Cell (T O : α → Prop) (z : α × Letter) : Prop := Full T z ∨ Plain O z

structure Band (T O : α → Prop) (R : α → α → Prop) (a b c d : α) : Prop where
  sym : ∀ {x y}, R x y → R y x
  triangles : Hamilton T R a b
  distinct : a ≠ b
  ordinary : Hamilton O R c d
  apart : ∀ x, T x → O x → False
  out : R b c
  close : R d a

variable {T O U V : α → Prop} {c d y : α} {i j : Letter}

theorem Band.flip (h : Band T O R a b c d) : Band T O R b a d c :=
  ⟨h.sym,h.triangles.rev h.sym,Ne.symm h.distinct,h.ordinary.rev h.sym,
    h.apart,h.sym h.close,h.sym h.out⟩

theorem Band.path (h : Band T O R a b c d) :
    Hamilton (fun t => T t ∨ O t) R a d :=
  h.triangles.join h.ordinary h.apart h.out

theorem fullAcross (h : Hamilton S R a b) (ends : a ≠ b ∨ i ≠ j) :
    Hamilton (Full S) (StripAdj R) (a,i) (b,j) :=
  (h.stripAcross all (mem_all i) (mem_all j) many ends).congr
    (fun _ => ⟨And.left,fun hz => ⟨hz,mem_all _⟩⟩)

theorem fullTo (h : Hamilton S R a b) (hx : S x)
    (sym : ∀ {x y}, R x y → R y x) (ends : a ≠ x ∨ i ≠ j) :
    Hamilton (Full S) (StripAdj R) (a,i) (x,j) :=
  (h.stripTo hx sym all (mem_all i) (mem_all j) many ends).congr
    (fun _ => ⟨And.left,fun hz => ⟨hz,mem_all _⟩⟩)

theorem fullReturn (h : Hamilton S R a b) (sym : ∀ {x y}, R x y → R y x)
    (ne : i ≠ j) : Hamilton (Full S) (StripAdj R) (a,i) (a,j) :=
  (h.stripReturn sym all (mem_all i) (mem_all j) ne).congr
    (fun _ => ⟨And.left,fun hz => ⟨hz,mem_all _⟩⟩)

theorem ordinaryTo (h : Hamilton S R a b) (hx : S x)
    (sym : ∀ {x y}, R x y → R y x) (hi : Rail i) :
    ∃ k, Rail k ∧ Hamilton (Plain S) (StripAdj R) (x,i) (a,k) := by
  obtain ⟨j,ne,hj⟩ : ∃ j, i ≠ j ∧ Rail j := by
    rcases hi with rfl | rfl
    · exact ⟨A,by decide,.inr rfl⟩
    · exact ⟨X,by decide,.inl rfl⟩
  obtain ⟨k,p⟩ := h.arbitraryAnchored hx sym ne
    (X := fun _ => pair) (fun _ _ => ⟨(mem_pair i).mpr hi,(mem_pair j).mpr hj⟩) (by
      intro t ht c hc ci cj
      have hc' := (mem_pair c).mp hc
      unfold Rail at *
      grind)
  exact ⟨k,(mem_pair k).mp p.ends.2.2,
    p.congr (fun _ => and_congr_right (fun _ => mem_pair _))⟩

noncomputable def cards (T : α → Prop) (x : α) : List Letter := by
  classical
  exact if T x then all else pair

theorem mem_cards (T : α → Prop) (x : α) (k : Letter) :
    k ∈ cards T x ↔ T x ∨ Rail k := by
  classical
  by_cases hx : T x
  · simp [cards,hx,mem_all]
  · simp [cards,hx,mem_pair]

theorem sheet_iff (T O : α → Prop) (z : α × Letter) :
    Sheet (fun t => T t ∨ O t) (cards T) z ↔ Cell T O z := by
  unfold Sheet Cell Full Plain
  rw [mem_cards]
  exact or_and_left.symm

private theorem two (T : α → Prop) (i : Letter) (hi : Rail i) :
    ∃ j, i ≠ j ∧ Rail j ∧ ∀ x, i ∈ cards T x ∧ j ∈ cards T x := by
  rcases hi with rfl | rfl
  · exact ⟨A,by decide,.inr rfl,fun x =>
      ⟨(mem_cards _ _ _).mpr (.inr (.inl rfl)),(mem_cards _ _ _).mpr (.inr (.inr rfl))⟩⟩
  · exact ⟨X,by decide,.inl rfl,fun x =>
      ⟨(mem_cards _ _ _).mpr (.inr (.inr rfl)),(mem_cards _ _ _).mpr (.inr (.inl rfl))⟩⟩

private theorem extraConnected (t : Hamilton T R a b) (sym : ∀ {x y}, R x y → R y x)
    (ij : i ≠ j) (hi : Rail i) (hj : Rail j) :
    PathConnected (Options (fun t => T t ∨ O t) (cards T) i j) (StripAdj R) := by
  apply optionsConnected (a := b) sym
  intro x _ k hk ki kj
  have hx : T x := ((mem_cards T x k).mp hk).resolve_right (by
    unfold Rail at *
    grind)
  obtain ⟨U,sub,p⟩ := t.tailFrom hx
  exact ⟨U,fun y hy => ⟨.inl (sub y hy),(mem_cards _ _ _).mpr (.inl (sub y hy))⟩,p⟩

/-- Reach the optional letter in the initial row, with any number of
ordinary rungs elsewhere in the order. -/
theorem returnP (t : Hamilton T R a b)
    (rows : Hamilton (fun z => T z ∨ O z) R x y) (tx : T x)
    (sym : ∀ {x y}, R x y → R y x) (hi : Rail i) :
    Hamilton (Cell T O) (StripAdj R) (x,i) (x,P) := by
  obtain ⟨j,ij,hj,labels⟩ := two T i hi
  have hp : Options (fun z => T z ∨ O z) (cards T) i j (x,P) := by
    refine ⟨⟨.inl tx,(mem_cards _ _ _).mpr (.inl tx)⟩,?_,?_⟩
    · rcases hi with rfl | rfl <;> simp
    · rcases hj with rfl | rfl <;> simp
  exact (rows.toOption sym ij (fun z _ => labels z) (extraConnected t sym ij hi hj) hp).congr
    (sheet_iff T O)

theorem Band.same (h : Band T O R a b c d) (hx : T x ∨ O x)
    (endpt : Cell T O (x,j)) (diff : X ≠ j) :
    Hamilton (Cell T O) (StripAdj R) (x,X) (x,j) := by
  obtain ⟨y,order,_⟩ := h.path.rotateFrom h.close hx
  cases j with
  | X => exact (diff rfl).elim
  | P =>
    have tx : T x := endpt.elim id (fun h => by
      rcases h.2 with hp | hp <;> cases hp)
    exact returnP h.triangles order tx h.sym (.inl rfl)
  | A =>
    have labels : ∀ z, X ∈ cards T z ∧ A ∈ cards T z :=
      fun z => ⟨(mem_cards _ _ _).mpr (.inr (.inl rfl)),
        (mem_cards _ _ _).mpr (.inr (.inr rfl))⟩
    have act : ∀ z, T z → Active (cards T) X A z :=
      fun z hz => ⟨P,(mem_cards _ _ _).mpr (.inl hz),by decide,by decide⟩
    have plural : PluralOptions (fun z => T z ∨ O z) (cards T) X A := by
      intro z _ _
      by_cases e : a = z
      · subst z
        exact ⟨b,.inl h.triangles.ends.2,act _ h.triangles.ends.2,Ne.symm h.distinct⟩
      · exact ⟨a,.inl h.triangles.ends.1,act _ h.triangles.ends.1,e⟩
    exact (order.returnRails h.sym diff (fun z _ => labels z)
      (extraConnected h.triangles h.sym diff (.inl rfl) (.inr rfl)) plural).congr
      (sheet_iff T O)

/-- Insert the ordinary run on the side whose endpoint pair includes P.
There is then no need to select a horizontal mark in advance. -/
theorem Band.trianglePair (h : Band T O R a b c d) (hx : T x) (hy : T y)
    (xy : x ≠ y) (j : Letter) :
    Hamilton (Cell T O) (StripAdj R) (x,X) (y,j) := by
  obtain ⟨s,t,p,L,U,orient,left,right,ds,em,lx,edge⟩ :=
    h.triangles.separate hx hy xy h.sym
  obtain ⟨q,r,plain,link⟩ : ∃ q r, Hamilton O R q r ∧ R t q := by
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,h.ordinary,h.out⟩
    · exact ⟨_,_,h.ordinary.rev h.sym,h.sym h.close⟩
  have uo : ∀ z, U z → O z → False :=
    fun z hu => h.apart z ((em z).mp (.inr hu))
  have rows := right.join plain uo link
  obtain ⟨k,kx,finish⟩ : ∃ k, k ≠ X ∧ Hamilton (Cell U O) (StripAdj R) (y,k) (y,j) := by
    cases j with
    | P => exact ⟨A,by decide,returnP right rows right.ends.1 h.sym (.inr rfl)⟩
    | X => exact ⟨P,by decide,(returnP right rows right.ends.1 h.sym (.inl rfl)).rev
        (fun h' => StripAdj.symmOf h.sym h')⟩
    | A => exact ⟨P,by decide,(returnP right rows right.ends.1 h.sym (.inr rfl)).rev
        (fun h' => StripAdj.symmOf h.sym h')⟩
  have first := (fullTo (left.rev h.sym) lx h.sym (.inr kx)).rev
    (fun h' => StripAdj.symmOf h.sym h')
  refine (first.join finish ?_ (.inl ⟨edge,rfl⟩)).congr ?_
  · intro z hz hz'
    exact hz'.elim (ds _ hz) (fun p => h.apart _ ((em _).mp (.inl hz)) p.1)
  · intro z
    change L z.1 ∨ U z.1 ∨ Plain O z ↔ T z.1 ∨ Plain O z
    rw [← em,or_assoc]

/-- Enter the triangular run at the end which does not carry the target. -/
theorem Band.mixed (h : Band T O R a b c d) (hx : O x) (hy : T y)
    (hi : Rail i) (j : Letter) : Hamilton (Cell T O) (StripAdj R) (x,i) (y,j) := by
  obtain ⟨m,n,p,q,tri,plain,link,my⟩ :
      ∃ m n p q, Hamilton T R m n ∧ Hamilton O R p q ∧ R p m ∧ m ≠ y := by
    by_cases e : b = y
    · subst y
      exact ⟨a,b,d,c,h.triangles,h.ordinary.rev h.sym,h.close,h.distinct⟩
    · exact ⟨b,a,c,d,h.triangles.rev h.sym,h.ordinary,h.sym h.out,e⟩
  obtain ⟨k,_,pre⟩ := ordinaryTo plain hx h.sym hi
  have post := fullTo (i := k) (j := j) tri hy h.sym (.inl my)
  exact (pre.join post (fun _ a b => h.apart _ b a.1)
    (.inl ⟨link,rfl⟩)).congr (fun _ => or_comm)

/-- The two ordinary subintervals leave on rails fixed by their own
parities. Two or more triangle positions bridge the arbitrary choices. -/
theorem Band.ordinaryPair (h : Band T O R a b c d) (hx : O x) (hy : O y)
    (xy : x ≠ y) (hi : Rail i) (hj : Rail j) :
    Hamilton (Cell T O) (StripAdj R) (x,i) (y,j) := by
  obtain ⟨s,t,p,L,U,orient,left,right,ds,em,lx,_⟩ :=
    h.ordinary.separate hx hy xy h.sym
  obtain ⟨m,n,tri,ne,link₁,link₂⟩ :
      ∃ m n, Hamilton T R m n ∧ m ≠ n ∧ R s m ∧ R n t := by
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨b,a,h.triangles.rev h.sym,Ne.symm h.distinct,h.sym h.out,h.sym h.close⟩
    · exact ⟨a,b,h.triangles,h.distinct,h.close,h.out⟩
  obtain ⟨k,_,pre⟩ := ordinaryTo left lx h.sym hi
  obtain ⟨l,_,post⟩ := ordinaryTo (right.rev h.sym) right.ends.1 h.sym hj
  have mid := fullAcross (i := k) (j := l) tri (.inl ne)
  have lead := pre.join mid
    (fun _ l t => h.apart _ t ((em _).mp (.inl l.1))) (.inl ⟨link₁,rfl⟩)
  refine (lead.join (post.rev (fun h' => StripAdj.symmOf h.sym h')) ?_
    (.inl ⟨link₂,rfl⟩)).congr ?_
  · intro z hz hu
    exact hz.elim (fun l => ds _ l.1 hu.1) (fun t => h.apart _ t ((em _).mp (.inr hu.1)))
  · intro z
    change (Plain L z ∨ Full T z) ∨ Plain U z ↔ Full T z ∨ Plain O z
    rw [or_comm (a := Plain L z),or_assoc]
    exact or_congr Iff.rfl (or_and_right.symm.trans (and_congr_left (fun _ => em z.1)))

/-- Circular-corridor entry lemma. -/
theorem Band.entry (h : Band T O R a b c d) (hx : T x ∨ O x)
    (hy : Cell T O (y,j)) (diff : (x,X) ≠ (y,j)) :
    Hamilton (Cell T O) (StripAdj R) (x,X) (y,j) := by
  by_cases xy : x = y
  · subst y; exact h.same hx hy (fun e => diff (Prod.ext rfl e))
  rcases hx with tx | ox <;> rcases hy with ty | oy
  · exact h.trianglePair tx ty xy j
  · exact (h.mixed oy.1 tx oy.2 X).rev (fun h' => StripAdj.symmOf h.sym h')
  · exact h.mixed ox ty (.inl rfl) j
  · exact h.ordinaryPair ox oy.1 xy (.inl rfl) oy.2

end Corridor
end Pivot
