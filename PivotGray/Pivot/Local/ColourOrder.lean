module
public import Pivot.Local.ColourBlocks

/-!
# Two colours on the exits of a line without forward jumps

For Lemma 7.2, read the extra blue blocks in reverse order, the red in
forward order. The last blue vertex has all trajectories ending at
the same blue exit. The distinguished right exit is kept separate.
-/

@[expose] public section
namespace Pivot.Line.Departure
variable {n : Nat} {G : Line n} {l r : State n} {C : Fin n → Nat → Prop}

def Region (G : Line n) (r : State n) (C : Fin n → Nat → Prop) (x : State n) :=
  ∃ i, Block G r C i x

theorem Region.notRight {x : State n} (h : Region G r C x) : x ≠ r := by
  obtain ⟨i,_,p,_⟩ := h
  exact fun eq => p.2 (congrFun eq i)

theorem disjoint (x : State n) (hx : Region G r C x)
    (hy : Region G r (fun i a => ¬ C i a) x) : False := by
  obtain ⟨i,_,p,_,_,hi⟩ := hx
  obtain ⟨j,_,q,_,_,hj⟩ := hy
  have e := p.unique q
  subst j; exact hj hi

theorem partition (hr : Right G r) (nj : ¬ HasJump G) (single : SingleForward G r)
    (x : State n) :
    Region G r C x ∨ Region G r (fun i a => ¬ C i a) x ↔ G.Valid x ∧ x ≠ r := by
  constructor
  · rintro (h|h)
    · exact ⟨by obtain ⟨i,hx,_⟩ := h; exact hx,h.notRight⟩
    · exact ⟨by obtain ⟨i,hx,_⟩ := h; exact hx,h.notRight⟩
  · rintro ⟨hx,ne⟩
    obtain ⟨i,p⟩ := departure ne
    have e := departure_exit G hr nj single hx p
    by_cases b : C i (x i)
    · exact .inl ⟨i,hx,p,e,p.2,b⟩
    · exact .inr ⟨i,hx,p,e,p.2,b⟩

theorem cyclePieces (hn : 0 < n) (ih : ∀ j, j ≤ n → H j)
    (rule : ∀ j, j < n → InwardRule j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j) (nj : ¬ HasJump G)
    (red : ¬ C ⟨0,hn⟩ (l ⟨0,hn⟩))
    (blue : ∃ i a, Allowed G r C i a) :
    ∃ i a j b t u p, Allowed G r C i a ∧ Allowed G r C j b ∧
      Allowed G r (fun i a => ¬ C i a) t u ∧
      Hamilton (Region G r C) Flip (Chain.set r j b) (inward l r i a) ∧
      Flip (inward l r i a) p ∧
      Hamilton (Region G r (fun i a => ¬ C i a)) Flip p (Chain.set r t u) := by
  let z : Fin n := ⟨0,hn⟩
  let D := fun i a => ¬ C i a
  have hz : Allowed G r D z (l z) :=
    ⟨⟨(hl z).1,(hl z).2.trans (by simp [leftHead,z])⟩,ne _,red⟩
  obtain ⟨i,⟨a,ha⟩,min⟩ := minIndex (fun i => ∃ a, Allowed G r C i a) blue
  obtain ⟨j,b,hb,bluepath⟩ := ordered ih rule hl hr ne nj
    (show Source G l r C i (ridge l r i) from .inl rfl) ha
  have start : ∃ x, Source G l r D z x ∧ Flip (inward l r i a) (Chain.set x z (l z)) := by
    by_cases eq : i = z
    · subst i
      refine ⟨ridge l r z,.inl rfl,z,?_,?_⟩
      · rw [middle,Chain.set_self]
        intro e; subst a; exact red ha.2.2
      · intro j jz
        rw [inward,Chain.set_other _ jz,Chain.set_other _ jz]
    · have zi : z.val < i.val := by have : z.val = 0 := rfl; omega
      refine ⟨inward l r i a,.inr ⟨i,a,zi,⟨ha.1,ha.2.1,fun h => h ha.2.2⟩,rfl⟩,?_⟩
      exact (flip_set (by rw [lower zi]; exact ne _)).symm
  obtain ⟨x,hx,seam⟩ := start
  obtain ⟨t,u,hu,redpath⟩ := ordered ih rule hl hr ne nj hx hz
  refine ⟨i,a,j,b,t,u,_,ha,hb,hu,(bluepath.rev Flip.symm).congr ?_,seam,redpath.congr ?_⟩
  · intro y
    exact ⟨fun ⟨s,_,hs⟩ => ⟨s,hs⟩,fun ⟨s,hs⟩ => ⟨s,min _ ⟨_,hs.2.2⟩,hs⟩⟩
  · intro y
    exact ⟨fun ⟨s,_,hs⟩ => ⟨s,hs⟩,fun ⟨s,hs⟩ => ⟨s,Nat.zero_le _,hs⟩⟩

/-- The two consecutive arcs of the colour cycle form a corridor band. -/
theorem colourBand (hn : 0 < n) (ih : ∀ j, j ≤ n → H j)
    (rule : ∀ j, j < n → InwardRule j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j) (nj : ¬ HasJump G)
    (red : ¬ C ⟨0,hn⟩ (l ⟨0,hn⟩))
    (blue : ∃ i a, Allowed G r C i a) :
    ∃ i a p q, Allowed G r C i a ∧
      Corridor.Band (fun x => x = r ∨ Region G r C x)
        (Region G r (fun i a => ¬ C i a)) Flip r (inward l r i a) p q := by
  obtain ⟨i,a,j,b,t,u,p,ha,hb,hu,bp,seam,rp⟩ := cyclePieces hn ih rule hl hr ne nj red blue
  have walk := (Hamilton.singleton r Flip).join bp
    (fun _ e h => h.notRight e) (flip_set hb.2.1).symm
  refine ⟨i,a,p,_,ha,Flip.symm,walk,Ne.symm bp.ends.2.notRight,rp,?_,seam,flip_set hu.2.1⟩
  rintro x (e|h) hx
  · exact hx.notRight e
  · exact disjoint _ h hx

theorem opened (hn : 0 < n) (ih : ∀ j, j ≤ n → H j)
    (rule : ∀ j, j < n → InwardRule j)
    (hl : Left G l) (hr : Right G r) (ne : ∀ j, l j ≠ r j) (nj : ¬ HasJump G)
    (single : SingleForward G r)
    (extra : ∃ i a, Exit G i a ∧ a ≠ l i ∧ a ≠ r i)
    (first : ∀ a, Exit G ⟨0,hn⟩ a → a = l ⟨0,hn⟩) :
    ∃ w, Flip r w ∧ Hamilton (fun z => G.Valid z ∧ z ≠ r) Flip (firstBreak l r) w := by
  let C := fun (i : Fin n) (_ : Nat) => 0 < i.val
  have blue : ∃ i a, Allowed G r C i a := by
    obtain ⟨i,a,ex,nl,nr⟩ := extra
    refine ⟨i,a,ex,nr,?_⟩
    by_cases h : i.val = 0
    · have eq : i = ⟨0,hn⟩ := Fin.ext h
      subst i; exact (nl (first a ex)).elim
    · exact Nat.pos_of_ne_zero h
  obtain ⟨i,a,j,b,t,u,p,_,hb,hu,bp,seam,rp⟩ := cyclePieces hn ih rule hl hr ne nj
    (C := C) (by simp [C]) blue
  have eq : Chain.set r t u = firstBreak l r := by
    have z : t.val = 0 := Nat.eq_zero_of_not_pos hu.2.2
    have ti : t = ⟨0,hn⟩ := Fin.ext z
    subst t
    have e := first _ hu.1
    subst u
    funext s
    by_cases is : s = ⟨0,hn⟩
    · subst s; simp [firstBreak]
    · rw [Chain.set_other _ is]
      simp [firstBreak,show s.val ≠ 0 from fun e => is (Fin.ext e)]
  have path := (bp.join rp disjoint seam).congr (partition hr nj single)
  rw [eq] at path
  exact ⟨_,(flip_set hb.2.1).symm,path.rev Flip.symm⟩

end Pivot.Line.Departure

