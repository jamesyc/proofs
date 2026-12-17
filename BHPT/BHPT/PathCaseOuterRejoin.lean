module
public import BHPT.PathCaseRejoin
public import BHPT.PathCaseRunCompose
public import BHPT.PathChestRuns

@[expose] public section

/-! Exact gluing across the D/F–G boundary. The middle run is the
three-edge run belonging to the actual outstanding index. The two
four-edge pieces are already physically paid. -/

namespace BHPT.PathCase

namespace Run
variable {v a b : Nat} {G : Graph v}

theorem append_site_cases (L : Run G a) (R : Run G b) (h apart)
    (i : Fin (a+b+1)) :
    (∃ x : Fin (a+1), i.val = x.val ∧ (L.append R h apart).site i = L.site x) ∨
    (∃ y : Fin (b+1), 0<y.val ∧ i.val = a+y.val ∧ (L.append R h apart).site i = R.site y) := by
  have i0 := i.isLt
  change (∃ x : Fin (a+1), i.val = x.val ∧
      (if q : i.val ≤ a then L.site ⟨i.val,by omega⟩ else R.site ⟨i.val-a,by omega⟩) = L.site x) ∨
    (∃ y : Fin (b+1), 0<y.val ∧ i.val = a+y.val ∧
      (if q : i.val ≤ a then L.site ⟨i.val,by omega⟩ else R.site ⟨i.val-a,by omega⟩) = R.site y)
  by_cases q : i.val ≤ a
  · exact .inl ⟨⟨i.val,by omega⟩,rfl,dite_eq_left q⟩
  · exact .inr ⟨⟨i.val-a,by omega⟩,by dsimp; omega,by dsimp; omega,dite_eq_right q⟩

@[simp] theorem append_start (L : Run G a) (R : Run G b) (h apart) :
    (L.append R h apart).site 0 = L.site 0 := by
  rcases L.append_site_cases R h apart 0 with p | p
  · obtain ⟨x,e,eq⟩ := p
    have hx : x=0 := Fin.ext e.symm
    simpa only [hx] using eq
  · obtain ⟨y,hy,e,_⟩ := p
    change 0 = a+y.val at e
    omega

@[simp] theorem append_finish (L : Run G a) (R : Run G b) (h apart) :
    (L.append R h apart).site (Fin.last (a+b)) = R.site (Fin.last b) := by
  rcases L.append_site_cases R h apart (Fin.last (a+b)) with p | p
  · obtain ⟨x,e,eq⟩ := p
    have xb := x.isLt
    change a+b=x.val at e
    have xlast : x=Fin.last a := Fin.ext (by change x.val=a; omega)
    have zero : (Fin.last b : Fin (b+1))=0 := Fin.ext (by change b=0; omega)
    exact eq.trans ((congrArg L.site xlast).trans (h.trans (congrArg R.site zero.symm)))
  · obtain ⟨y,_,e,eq⟩ := p
    have ylast : y=Fin.last b := Fin.ext (by change a+b=a+y.val at e; change y.val=b; omega)
    exact eq.trans (congrArg R.site ylast)

@[simp] theorem lift_site {H : Graph v} (R : Run G a) (h : G.edges ⊆ H.edges) (i : Fin (a+1)) :
    (R.lift h).site i = R.site i := rfl

end Run

structure OuterEleven (G : Graph v) where
  left : Run G 4
  right : Run G 4
  apart : ∀ x y, left.site x ≠ right.site y

namespace OuterEleven
variable {v : Nat} {G : Graph v} (A : OuterEleven G)

def midpointAvoids (M : Run G 3) : Prop :=
  ∀ x, M.interior x → (∀ i, A.left.site i ≠ x) ∧ (∀ i, A.right.site i ≠ x)

private theorem splice_left_apart (M : Run G 3)
    (tail : M.site (Fin.last 3) = A.right.site 0) (fresh : A.midpointAvoids M) :
    ∀ x : Fin 5, ∀ y : Fin 4, 0<y.val → A.left.site x ≠ M.site y := by
  intro x y hy
  by_cases g : y=Fin.last 3
  · rw [g,tail]
    exact A.apart x 0
  · have e : y.val < 3 := by
      have y0 := y.isLt
      by_cases z : y.val=3
      · exact False.elim (g (Fin.ext z))
      · omega
    exact (fresh _ ⟨y,hy,e,rfl⟩).1 x

private theorem splice_right_apart (M : Run G 3)
    (head : A.left.site (Fin.last 4) = M.site 0)
    (tail : M.site (Fin.last 3) = A.right.site 0) (fresh : A.midpointAvoids M) :
    ∀ x : Fin 8, ∀ y : Fin 5, 0<y.val →
      (A.left.append M head (A.splice_left_apart M tail fresh)).site x ≠ A.right.site y := by
  intro x y hy
  rcases A.left.append_site_cases M head (A.splice_left_apart M tail fresh) x with p | p
  · obtain ⟨i,_,e⟩ := p
    rw [e]
    exact A.apart i y
  · obtain ⟨i,h,_,e⟩ := p
    rw [e]
    by_cases z : i=Fin.last 3
    · rw [z,tail]
      exact fun e => by
        have q := congrArg Fin.val (A.right.inj e)
        change 0=y.val at q
        omega
    · have q : i.val<3 := by
        have i0 := i.isLt
        by_cases w : i.val=3
        · exact False.elim (z (Fin.ext w))
        · omega
      exact ((fresh _ ⟨i,h,q,rfl⟩).2 y).symm

/-- Real eleven-edge path, using exactly the two staged outer stocks
and the matched three-edge stock, in their order. -/
def splice (M : Run G 3) (head : A.left.site (Fin.last 4) = M.site 0)
    (tail : M.site (Fin.last 3) = A.right.site 0) (fresh : A.midpointAvoids M) : Run G 11 :=
  (A.left.append M head (A.splice_left_apart M tail fresh)).append A.right
    ((Run.append_finish A.left M head _).trans tail) (A.splice_right_apart M head tail fresh)

@[simp] theorem splice_start (M : Run G 3) (head tail fresh) :
    (A.splice M head tail fresh).site 0 = A.left.site 0 := by
  simp [splice]

@[simp] theorem splice_finish (M : Run G 3) (head tail fresh) :
    (A.splice M head tail fresh).site (Fin.last 11) = A.right.site (Fin.last 4) := by
  exact Run.append_finish _ _ _ _

theorem splice_edges (M : Run G 3) (head tail fresh) :
    (A.splice M head tail fresh).edges = A.left.edges ++ M.edges ++ A.right.edges := by
  simp only [splice,Run.append_edges]

/-- Any interior slot of an eleven-edge splice belongs either to an
already stored outer interior/anchor or to a newly used middle site.
Neither original outer endpoint is reported as newly added. -/
theorem splice_interior (M : Run G 3) (head tail fresh) {x : Fin v}
    (h : (A.splice M head tail fresh).interior x) :
    (∃ i : Fin 5, 0<i.val ∧ A.left.site i=x) ∨
    (∃ i : Fin 5, i.val<4 ∧ A.right.site i=x) ∨ M.interior x := by
  let L := A.left.append M head (A.splice_left_apart M tail fresh)
  let hh : L.site (Fin.last 7) = A.right.site 0 :=
    (Run.append_finish A.left M head (A.splice_left_apart M tail fresh)).trans tail
  let aa := A.splice_right_apart M head tail fresh
  obtain ⟨k,k1,k2,e⟩ := h
  have e' : (L.append A.right hh aa).site k = x := e
  rcases L.append_site_cases A.right hh aa k with p|p
  · obtain ⟨q,qv,qe⟩ := p
    rcases A.left.append_site_cases M head _ q with y|y
    · obtain ⟨i,iv,ie⟩ := y
      exact .inl ⟨i,by omega,ie.symm.trans (qe.symm.trans e')⟩
    · obtain ⟨i,i0,iv,ie⟩ := y
      have ix := ie.symm.trans (qe.symm.trans e')
      by_cases z : i=Fin.last 3
      · exact .inr (.inl ⟨0,by decide,tail.symm.trans (by simpa only [z] using ix)⟩)
      · have n : i.val<3 := by
          have h := i.isLt
          by_cases w : i.val=3
          · exact False.elim (z (Fin.ext w))
          · omega
        exact .inr (.inr ⟨i,i0,n,ix⟩)
  · obtain ⟨q,_,qv,qe⟩ := p
    exact .inr (.inl ⟨q,by omega,qe.symm.trans e'⟩)

end OuterEleven

namespace FStock
variable {n j : Nat} {L : SideLayout n} {F : FStock L j} {G : Graph (hostOrder n)}

structure AnchoredOuter (F : FStock L j) (a : F.Task) (G : Graph (hostOrder n)) where
  arm : OuterEleven G
  start : arm.left.site (Fin.last 4) = L.left.toFun a.val.2
  finish : arm.right.site 0 = L.right.toFun a.val.2
  leftStored : ∀ i, arm.left.site i ∈ F.forbidden a.val.1
  rightStored : ∀ i, arm.right.site i ∈ F.forbidden a.val.1

namespace AnchoredOuter
variable {a : F.Task} (A : F.AnchoredOuter a G)

def complete (R : F.PaidRuns) (sub : F.residual.edges ⊆ G.edges) : Run G 11 :=
  A.arm.splice ((R.part a).lift sub) (A.start.trans (R.start a).symm)
    ((R.finish a).trans A.finish.symm) (by
      intro x hx
      have no := R.fresh a x hx
      exact ⟨fun i e => no (e ▸ A.leftStored i),fun i e => no (e ▸ A.rightStored i)⟩)

@[simp] theorem complete_start (R : F.PaidRuns) (sub) :
    (A.complete R sub).site 0 = A.arm.left.site 0 := by
  unfold complete
  exact OuterEleven.splice_start _ _ _ _ _

@[simp] theorem complete_finish (R : F.PaidRuns) (sub) :
    (A.complete R sub).site (Fin.last 11) = A.arm.right.site (Fin.last 4) := by
  unfold complete
  exact OuterEleven.splice_finish _ _ _ _ _

theorem complete_edges (R : F.PaidRuns) (sub : F.residual.edges ⊆ G.edges) :
    (A.complete R sub).edges = A.arm.left.edges ++ (R.part a).edges ++ A.arm.right.edges := by
  unfold complete
  exact (A.arm.splice_edges ((R.part a).lift sub) _ _ _).trans
    (congrArg (fun es => A.arm.left.edges ++ es ++ A.arm.right.edges) (Run.lift_edges (R.part a) sub))

theorem complete_interior (R : F.PaidRuns) (sub) {x : Fin (hostOrder n)}
    (h : (A.complete R sub).interior x) :
    (∃ i : Fin 5, 0<i.val ∧ A.arm.left.site i=x) ∨
    (∃ i : Fin 5, i.val<4 ∧ A.arm.right.site i=x) ∨ (R.part a).interior x :=
  A.arm.splice_interior ((R.part a).lift sub) _ _ _ h

end AnchoredOuter
end FStock
end BHPT.PathCase
