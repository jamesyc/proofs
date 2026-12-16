module
public import Pivot.Local.Detour

/-!
# Strips of cliques

A strip having at least three letters per row is Hamilton-connected,
without requiring edges beyond the matching edges of the row order.
This also supplies the marked triangle used in the parallel-label case.
-/

@[expose] public section
namespace Pivot
variable {α β : Type} {S : α → Prop} {R : α → α → Prop}
    {u v w x y : α} {i j k : β}

def ThreeLabels (X : List β) : Prop :=
  ∃ p q r, p ∈ X ∧ q ∈ X ∧ r ∈ X ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r

def ProductRows (S : α → Prop) (X : List β) (z : α × β) : Prop :=
  S z.1 ∧ z.2 ∈ X

theorem Hamilton.stripAcross (h : Hamilton S R u v) (X : List β)
    (hi : i ∈ X) (hj : j ∈ X) (many : ThreeLabels X) (ends : u ≠ v ∨ i ≠ j) :
    Hamilton (ProductRows S X) (StripAdj R) (u,i) (v,j) := by
  by_cases e : u = v
  · subst v
    have ne := ends.resolve_left (fun h => h rfl)
    apply ((clique X hi hj ne).atPosition u R).congr
    intro z
    exact and_congr_left (fun _ => ⟨fun e => e.symm ▸ h.ends.1,h.sole _⟩)
  · exact h.strip X hi hj many e

theorem Hamilton.stripReturn (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (X : List β)
    (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j) :
    Hamilton (ProductRows S X) (StripAdj R) (u,i) (u,j) := by
  apply h.optionalRails sym (fun _ => X) ne (fun _ _ => ⟨hi,hj⟩)
  intro x hx k hk _ _
  obtain ⟨T,sub,p⟩ := h.tailFrom hx
  exact ⟨T,fun t ht => ⟨sub t ht,hk⟩,p⟩

/-- One endpoint on the first row and the other at any prescribed row. -/
theorem Hamilton.stripTo (h : Hamilton S R u v) (hw : S w)
    (sym : ∀ {x y}, R x y → R y x) (X : List β)
    (hi : i ∈ X) (hj : j ∈ X) (many : ThreeLabels X) (ends : u ≠ w ∨ i ≠ j) :
    Hamilton (ProductRows S X) (StripAdj R) (u,i) (w,j) := by
  by_cases e : u = w
  · subst w
    exact h.stripReturn sym X hi hj (ends.resolve_left (fun f => f rfl))
  obtain ⟨p,L,U,left,right,ds,em,edge⟩ := h.cutBefore hw e
  obtain ⟨k,hk,ik,kj⟩ := thirdLabel many i j
  have pre := left.stripAcross X hi hk many (.inr ik)
  have post := right.stripReturn sym X hk hj kj
  refine (pre.join post (fun _ a b => ds _ a.1 b.1) (.inl ⟨edge,rfl⟩)).congr ?_
  intro z
  exact or_and_right.symm.trans (and_congr_left (fun _ => em z.1))

/-- Two prescribed endpoints, including the case of one common row. -/
theorem Hamilton.stripAnywhere (h : Hamilton S R u v) (hx : S x) (hy : S y)
    (sym : ∀ {x y}, R x y → R y x) (X : List β)
    (hi : i ∈ X) (hj : j ∈ X) (many : ThreeLabels X) (ends : x ≠ y ∨ i ≠ j) :
    Hamilton (ProductRows S X) (StripAdj R) (x,i) (y,j) := by
  by_cases e : x = y
  · subst y
    have ij := ends.resolve_left (fun f => f rfl)
    by_cases ux : u = x
    · subst x
      exact h.stripReturn sym X hi hj ij
    obtain ⟨p,L,U,left,right,ds,em,edge⟩ := h.cutBefore hx ux
    obtain ⟨k,hk,ik,kj⟩ := thirdLabel many i j
    have back := (left.rev sym).stripReturn sym X hi hk ik
    have one := Hamilton.singleton (x,i) (StripAdj R)
    have before := one.join back (by
      rintro _ rfl a
      exact ds _ a.1 right.ends.1) (.inl ⟨sym edge,rfl⟩)
    -- At x the first label i has already been used. Start with the
    -- remaining clique at x and attach the rest across its k-j edge.
    obtain ⟨Y,_,ey⟩ := nodupSelect X (fun b => b ≠ i)
    have here := (clique Y ((ey k).mpr ⟨hk,Ne.symm ik⟩)
      ((ey j).mpr ⟨hj,Ne.symm ij⟩) kj).atPosition x R
    have finish : Hamilton (fun z => ProductRows U X z ∧ z ≠ (x,i))
        (StripAdj R) (x,k) (x,j) := by
      by_cases xv : x = v
      · subst v
        apply here.congr
        rintro ⟨t,b⟩
        change t = x ∧ b ∈ Y ↔ (U t ∧ b ∈ X) ∧ (t,b) ≠ (x,i)
        rw [ey]
        by_cases tx : t = x
        · subst t; simp [right.ends.1]
        · simp [tx,show ¬ U t from fun ht => tx (right.sole t ht)]
      obtain ⟨s,se,tail⟩ := right.uncons xv
      -- If there are other labels at x they may precede k's departure;
      -- use the first edge of the restricted clique as the insertion site.
      obtain ⟨d,de,last⟩ := (clique Y ((ey k).mpr ⟨hk,Ne.symm ik⟩)
        ((ey j).mpr ⟨hj,Ne.symm ij⟩) kj).uncons kj
      have hd := last.ends.1.1
      have bush := tail.stripReturn sym X hk ((ey _).mp hd).1 de
      have open' := (Hamilton.singleton (x,k) (StripAdj R)).join bush
        (by rintro _ rfl a; exact a.1.2 rfl) (.inl ⟨se,rfl⟩)
      refine (open'.join (last.atPosition x R) ?_ (.inl ⟨sym se,rfl⟩)).congr ?_
      · rintro ⟨t,b⟩ (a|a) ⟨e,hb⟩
        · cases a; exact hb.2 rfl
        · exact a.1.2 e
      · rintro ⟨t,b⟩
        change (((t,b) = (x,k) ∨ ((U t ∧ t ≠ x) ∧ b ∈ X)) ∨
          (t = x ∧ b ∈ Y ∧ b ≠ k)) ↔ (U t ∧ b ∈ X) ∧ (t,b) ≠ (x,i)
        rw [ey]
        by_cases tx : t = x
        · subst t
          by_cases bk : b = k
          · subst b; simp [right.ends.1,hk,Ne.symm ik]
          · simp [right.ends.1,bk]
        · simp [tx]
    refine (before.join finish ?_ (.inl ⟨edge,rfl⟩)).congr ?_
    · intro z h' hz
      exact h'.elim hz.2 (fun a => ds _ a.1 hz.1.1)
    · intro z
      constructor
      · rintro ((e|a)|b)
        · subst z; exact ⟨hx,hi⟩
        · exact ⟨(em _).mp (.inl a.1),a.2⟩
        · exact ⟨(em _).mp (.inr b.1.1),b.1.2⟩
      · intro hz
        by_cases e' : z = (x,i)
        · exact .inl (.inl e')
        rcases (em _).mpr hz.1 with l|r
        · exact .inl (.inr ⟨l,hz.2⟩)
        · exact .inr ⟨⟨r,hz.2⟩,e'⟩
  obtain ⟨_,_,p,L,U,_,left,right,ds,em,lx,edge⟩ := h.separate hx hy e sym
  obtain ⟨k,hk,ik,kj⟩ := thirdLabel many i j
  have pre := ((left.rev sym).stripTo lx sym X hk hi many (.inr (Ne.symm ik))).rev
    (fun h => StripAdj.symmOf sym h)
  have post := right.stripReturn sym X hk hj kj
  refine (pre.join post (fun _ a b => ds _ a.1 b.1) (.inl ⟨edge,rfl⟩)).congr ?_
  intro z
  exact or_and_right.symm.trans (and_congr_left (fun _ => em z.1))

/-- A triangle over the initial row, retaining the terminal edge k-j.
This is the marked edge for the last insertion of a parallel label. -/
theorem Hamilton.markedTriangle (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j) :
    Marked (ProductRows S [i,k,j]) (StripAdj R) (u,i) (u,j) (u,k) (u,j) := by
  have first : Hamilton (fun z : α × β => S z.1 ∧ z.2 ∈ [i,k,j] ∧ z ≠ (u,j))
      (StripAdj R) (u,i) (u,k) := by
    have a := Hamilton.singleton (u,i) (StripAdj R)
    have b := Hamilton.singleton (u,k) (StripAdj R)
    by_cases uv : u = v
    · subst v
      apply (a.join b (fun _ e f => ik (congrArg Prod.snd (e.symm.trans f)))
        (.inr ⟨rfl,ik⟩)).congr
      rintro ⟨t,c⟩
      by_cases tu : t = u
      · subst t
        simp only [Prod.mk.injEq,List.mem_cons,List.not_mem_nil,or_false,h.ends.1,true_and]
        grind
      · simp [tu,show ¬ S t from fun ht => tu (h.sole t ht)]
    obtain ⟨t,edge,tail⟩ := h.uncons uv
    have bush := tail.stripReturn sym [i,k,j] (by simp : i ∈ [i,k,j]) (by simp) ik
    have lead := a.join bush (by rintro _ rfl hz; exact hz.1.2 rfl) (.inl ⟨edge,rfl⟩)
    refine (lead.join b ?_ (.inl ⟨sym edge,rfl⟩)).congr ?_
    · rintro _ (e|z) rfl
      · exact ik (congrArg Prod.snd e.symm)
      · exact z.1.2 rfl
    · rintro ⟨r,c⟩
      by_cases e : r = u
      · subst r
        simp only [ProductRows, Prod.mk.injEq, List.mem_cons, List.not_mem_nil, or_false,
          h.ends.1, true_and, ne_eq, not_true_eq_false, and_false, false_and]
        grind
      · simp [ProductRows,e]
  refine (first.markJoin (Hamilton.singleton (u,j) (StripAdj R)) (fun _ hz => hz.2.2)
    (.inr ⟨rfl,kj⟩)).congr ?_
  intro z
  exact ⟨fun hz => hz.elim (fun a => ⟨a.1,a.2.1⟩) (by rintro rfl; exact ⟨h.ends.1,by simp⟩),
    fun hz => (Classical.em (z = (u,j))).elim Or.inr (fun ne => .inl ⟨hz.1,hz.2,ne⟩)⟩

end Pivot
