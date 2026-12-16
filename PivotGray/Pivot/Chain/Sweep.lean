module
public import Pivot.Chain.PierWalk
public import Pivot.Chain.InwardEnds
public import Pivot.Chain.Simplify
public import Pivot.Local.RowPair

/-!
# Parity repair by a marked pair of rows

If two neighbouring rows have a common extra inward state, both
ordinary ends of either row can be joined to it. This allows either
orientation of the rest of the sweep without changing its prescribed
last vertex.
-/
@[expose] public section
namespace Pivot
open Line

namespace RowPair
variable {I V : Type} {S T U : I → Prop} {Q : I → I → Prop}
    {F : I → V → Prop} {R : V → V → Prop} {l r : I → V}
    {x y p q : I} {a b z : V}

/-- Start a sweep at the extra port of the first row. -/
theorem fromHub (g : RowPair S Q F R l r) (path : Hamilton T Q x y) (xy : x ≠ y)
    (sub : ∀ i, T i → S i) (el : Hamilton (F x) R a (l x))
    (er : Hamilton (F x) R a (r x)) (last : Hamilton (F y) R (r y) z) :
    Hamilton (RowUnion T F) R a z := by
  obtain ⟨t,xt,tail⟩ := path.uncons xy
  obtain ⟨i,hi,rest⟩ := g.choose tail (fun _ h => sub _ h.1) last
  have first : ∃ j, Hamilton (F x) R a j ∧ R j i := by
    rcases hi with rfl | rfl
    · exact ⟨_,el,g.seamL _ _ xt⟩
    · exact ⟨_,er,g.seamR _ _ xt⟩
  obtain ⟨j,first,edge⟩ := first
  refine (first.join rest ?_ edge).congr ?_
  · rintro w hx ⟨k,⟨hk,ne⟩,hw⟩
    exact g.dis _ (sub _ hk) _ (sub _ path.ends.1) ne _ hw hx
  · intro w
    constructor
    · rintro (hw | ⟨k,hk,hw⟩)
      · exact ⟨x,path.ends.1,hw⟩
      · exact ⟨k,hk.1,hw⟩
    · rintro ⟨k,hk,hw⟩
      by_cases eq : k = x
      · exact .inl (eq ▸ hw)
      · exact .inr ⟨k,⟨hk,eq⟩,hw⟩

theorem repair (g : RowPair S Q F R l r) (path : Marked S Q x y p q)
    (qy : q ≠ y) (last : Hamilton (F y) R (r y) z)
    (al : Hamilton (F p) R (l p) a) (ar : Hamilton (F p) R (r p) a)
    (bl : Hamilton (F q) R (l q) b) (br : Hamilton (F q) R (r q) b)
    (edge : R a b) : Hamilton (RowUnion S F) R (l x) z := by
  obtain ⟨A,B,u,v,d,mem,_⟩ := path
  have sa : ∀ i, A i → S i := fun _ h => (mem _).mp (.inl h)
  have sb : ∀ i, B i → S i := fun _ h => (mem _).mp (.inr h)
  have plan : Weave.Plan A Q p F R l r (fun w => w = a) :=
    ⟨fun i hi j hj => g.dis i (sa _ hi) j (sa _ hj),fun _ h _ => g.single _ (sa _ h),
      ⟨a,rfl,al⟩,⟨a,rfl,ar⟩,fun i _ j _ => g.seamL i j,fun i _ j _ => g.seamR i j⟩
  have left := plan.weave_to g.symR u
  have right := g.fromHub v qy sb (bl.rev g.symR) (br.rev g.symR) last
  refine (left.join right ?_ edge).congr ?_
  · rintro w ⟨i,hi,wi⟩ ⟨j,hj,wj⟩
    exact g.dis _ (sa _ hi) _ (sb _ hj) (fun e => d _ (e ▸ hi) hj) _ wi wj
  · intro w
    simp only [RowUnion,← mem,or_and_right,exists_or]

end RowPair

/-- Data at an internal exit. Positions before the cut form an
ordinary line in every exterior row. -/
structure Repair (n m : Nat) where
  P : Ring (n+m)
  hn : 1 < n
  e : Nat
  a : Nat
  inner : Exit P.G ((lastPos n (by omega)).castAdd (m+1)) e
  outer : P.LastExit a
  h : ∀ j, j ≤ n+m+1 → H j

namespace Repair
noncomputable section
variable {n m : Nat} (D : Repair n m)

abbrev G := D.P.G
abbrev d (_ : Repair n m) := interval n (m+1)
abbrev t := lastPos n (by have := D.hn; omega)
abbrev X := D.G.exterior D.d
abbrev net (y : State (m+1)) := D.G.interior D.d y
abbrev L := D.P.l ∘ D.d.lo
abbrev C := D.P.c ∘ D.d.lo
abbrev R := turn (k := n) (m := m+1) D.P.c D.e
abbrev first := D.P.l ∘ D.d.hi
abbrev final := D.P.c ∘ D.d.hi
abbrev E := firstBreak D.L D.C
abbrev allRows (y : State (m+1)) := (D.net y).Valid

theorem left (y : State (m+1)) : Left (D.net y) D.L :=
  int_left (k := n) (m := m+1) D.G D.P.left _

theorem right (y : State (m+1)) : Right (D.net y) D.R :=
  int_right_exit (k := n) (m := m+1) D.G D.P.forward (by have := D.hn; omega) D.inner _

theorem diff (i : Fin n) : D.L i ≠ D.R i := by
  intro e
  have bad := (D.left D.final i).2
  rw [e,(D.right _ _).2] at bad
  exact left_right_ne D.hn bad.symm

theorem regular (y : State (m+1)) : Hamilton (D.allRows y) Flip D.L D.R :=
  full _ (D.h n (by omega)) D.hn (D.left y) (D.right y)

theorem extLeft : Left D.X D.first := ext_left (k := n) (m := m+1) D.G D.P.left

theorem extRight : Right D.X D.final :=
  ext_final (k := n) (m := m+1) D.G D.P.forward (final_closing (k := n) (m := m+1) D.G D.P.closing (by have := D.hn; omega))

theorem extExit : Exit D.X (Fin.last m) D.a := by
  refine ⟨D.outer.1,?_⟩
  change D.d.outside (D.G.head (Fin.last (n+m)) D.a) = none
  rw [D.outer.2,Split.outside_none]

theorem ab : D.a ≠ D.final (Fin.last m) := by
  intro eq
  change D.a = D.P.c (Fin.last (n+m)) at eq
  have bad := D.outer.2
  rw [eq,(D.P.closing _ rfl).2] at bad
  contradiction

theorem extOrder : Hamilton D.X.Valid Flip D.first D.final :=
  to_full D.X (D.h _ (by omega)) D.extLeft D.extRight (fun i => D.P.diff _)

def pier (pos : 0 < m) : Pier m :=
  ⟨D.X,D.first,D.final,D.a,pos,D.extLeft,D.extRight,fun _ => D.P.diff _,D.extExit,D.ab⟩

theorem finalClose : Closing (D.net D.final) D.C :=
  int_close_final (k := n) (m := m+1) D.G D.P.forward D.P.closing (by omega) (by have := D.hn; omega)

theorem finish : Hamilton (D.allRows D.final) Flip D.R D.E := by
  apply Hamilton.rev (R := Flip) _ Flip.symm
  exact ER (D.net _) D.hn (fun j hj => D.h j (by omega)) (D.left _) (D.right _)
    D.finalClose (fun i hi => (ite_eq_right (by omega)).symm) (fun _ => D.P.diff _)

theorem pasteL : D.d.paste D.L D.first = D.P.l := D.d.paste_eta _

theorem pasteE : D.d.paste D.E D.final = D.P.E :=
  paste_break (by have := D.hn; omega) _ _

theorem sweep (finishL : Hamilton (D.allRows D.final) Flip D.L D.E) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  obtain ⟨z,hz,p⟩ := D.G.weave D.d (T := fun x => x = D.E) D.extOrder
    (fun y _ _ => D.regular y) ⟨D.E,rfl,finishL⟩ ⟨D.E,rfl,D.finish⟩
  change z = D.E at hz
  subst z
  rw [D.pasteL,D.pasteE] at p
  exact p

def inward (i : Fin n) (a : Nat) (j : Fin n) :=
  if j.val < i.val then D.R j else if j = i then a else D.L j

theorem reach {i : Fin n} {a : Nat} (al : a ≠ D.L i) (ar : a ≠ D.R i)
    {y : State (m+1)} (ex : Exit (D.net y) i a) :
    Hamilton (D.allRows y) Flip D.L (D.inward i a) ∧
    Hamilton (D.allRows y) Flip D.R (D.inward i a) := by
  have eq : D.inward i a i = a := by simp [inward]
  have t : Inward (D.net y) D.L D.R (D.inward i a) := by
    refine ⟨i,by rw [eq]; exact ex,?_,?_⟩
    · intro j hj; simp [inward,hj]
    · intro j hj; simp [inward,show ¬ j.val < i.val by omega,show j ≠ i by omega]
  have small : ∀ j, j ≤ n → H j := fun j hj => D.h j (by omega)
  exact ⟨start_inward _ small (D.left y) (D.right y) D.diff t
      (fun e => al (eq.symm.trans (congrFun e.symm i))),
    (inward_end _ small (D.left y) (D.right y) D.diff t
      (fun e => ar (eq.symm.trans (congrFun e i)))).rev Flip.symm⟩

theorem paired {p q : State (m+1)} (mark : Marked D.X.Valid Flip D.first D.final p q)
    (nq : q ≠ D.final) {i : Fin n} {a : Nat} (al : a ≠ D.L i) (ar : a ≠ D.R i)
    (ex : Exit (D.net p) i a) (ey : Exit (D.net q) i a) :
    Hamilton D.G.Valid Flip D.P.l D.P.E := by
  have rows : RowPair D.X.Valid Flip (D.d.row D.allRows) Flip
      (D.d.paste D.L) (D.d.paste D.R) := by
    refine ⟨Flip.symm,Flip.symm,?_,fun y _ => D.d.row_path (D.regular y),
      fun _ _ e => D.d.flip_hi _ e,fun _ _ e => D.d.flip_hi _ e⟩
    rintro u _ v _ ne _ ⟨x,_,rfl⟩ ⟨y,_,eq⟩
    exact ne (D.d.paste_inj eq).2.symm
  obtain ⟨pl,pr⟩ := D.reach al ar ex
  obtain ⟨ql,qr⟩ := D.reach al ar ey
  have eq : Flip p q := by obtain ⟨_,_,_,_,_,_,e⟩ := mark; exact e
  have t := rows.repair mark nq (D.d.row_path D.finish) (D.d.row_path pl)
    (D.d.row_path pr) (D.d.row_path ql) (D.d.row_path qr) (D.d.flip_hi _ eq)
  rw [D.pasteL,D.pasteE] at t
  exact t.congr (D.G.rows_valid _)

end
end Repair
end Pivot
