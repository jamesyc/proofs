module
public import BHPT.AtomDecompCount

@[expose] public section

namespace BHPT.AtomPrep.ForestRoutes
open Decomp
variable {n : Nat} (R : ForestRoutes (Fin n))
variable {A : List (Fin n)} {u v x y z p q : Fin n}

/-- The free run beginning at the child u immediately below an
anchor, ending before the next anchor in each downward direction. -/
def Band (A : List (Fin n)) (u x : Fin n) : Prop :=
  R.Under u x ∧ ∀ z,R.Under u z→R.Under z x→z∉A

def Crown (A : List (Fin n)) (u : Fin n) : Prop :=
  u∉A ∧ ∃ p∈A,R.Child p u

def Boundary (A : List (Fin n)) (u p : Fin n) : Prop :=
  p∈A ∧ ∃ x, R.Band A u x ∧ R.Link x p

noncomputable def crowns (A : List (Fin n)) := vertices (R.Crown A)
noncomputable def piece (A : List (Fin n)) (u : Fin n) := vertices (R.Band A u)
noncomputable def face (A : List (Fin n)) (u : Fin n) := vertices (R.Boundary A u)

theorem band_self (h : u∉A) : R.Band A u u :=
  ⟨R.refl _,fun _ a b m => h ((R.antisymm b a) ▸ m)⟩

theorem band_out (b : R.Band A u x) : x∉A := b.2 _ b.1 (R.refl _)

theorem band_up (b : R.Band A u x) (a : R.Under u y) (c : R.Under y x) :
    R.Band A u y := ⟨a,fun z hz zy => b.2 z hz (R.trans zy c)⟩

theorem band_down (b : R.Band A u x) (c : R.Child x y) (h : y∉A) : R.Band A u y := by
  refine ⟨R.trans b.1 (R.child_above c).1,?_⟩
  intro z a d
  by_cases e : z=y
  · exact e.symm ▸ h
  · exact b.2 _ a (R.child_step c ⟨d,e⟩)

theorem band_same (a : R.Crown A u) (b : R.Band A u x) (e : R.Link x y)
    (h : y∉A) : R.Band A u y := by
  rcases e with c|c
  · exact R.band_down b c h
  · have ne : u≠x := by
      intro eq
      obtain ⟨p,hp,k⟩ := a.2
      subst x
      exact h ((R.parent_unique k c) ▸ hp)
    exact R.band_up b (R.child_step c ⟨b.1,ne⟩) (R.child_above c).1

theorem band_parent (b : R.Band A u x) (a : p∈A) (c : R.Child p x) : x=u := by
  by_cases eq : x=u
  · exact eq
  · exact False.elim (b.2 _ (R.child_step c ⟨b.1,Ne.symm eq⟩) (R.child_above c).1 a)

theorem band_mono_unique (b : R.Band A u x) (d : R.Band A v x)
    (a : R.Crown A v) (m : R.Under u v) : u=v := by
  obtain ⟨p,hp,c⟩ := a.2
  exact (R.band_parent (R.band_up b m d.1) hp c).symm

theorem band_unique (a : R.Crown A u) (c : R.Crown A v)
    (b : R.Band A u x) (d : R.Band A v x) : u=v := by
  rcases R.linear b.1 d.1 with m|m
  · exact R.band_mono_unique b d c m
  · exact (R.band_mono_unique d b a m).symm

theorem band_exists (a : p∈A) (px : R.Under p x) (h : x∉A) :
    ∃ u,R.Crown A u ∧ R.Band A u x := by
  let L := (R.route x).filter (fun y => decide (y∈A))
  have k : p∈L := List.mem_filter.mpr ⟨px,decide_eq_true a⟩
  obtain ⟨q,m,w⟩ := max_on_nonempty L (fun y => (R.route y).length)
    (fun e => by rw [e] at k; cases k)
  obtain ⟨qx,ha⟩ := List.mem_filter.mp m
  have qa := of_decide_eq_true ha
  obtain ⟨u,c,d⟩ := R.first_child qx (fun e => h (e.symm ▸ qa))
  have b : R.Band A u x := by
    refine ⟨d,?_⟩
    intro z uz zx za
    have le := w z (List.mem_filter.mpr ⟨zx,decide_eq_true za⟩)
    exact Nat.not_le.mpr (R.lt_depth (R.above_trans (R.child_above c) uz)) le
  exact ⟨u,⟨b.2 u (R.refl _) d,q,qa,c⟩,b⟩

/-- Propagation along the exact free path. It is enough to check a
single ordinary parent/child step. -/
theorem band_induction (P : Fin n → Prop) (hu : P u)
    (step : ∀ x y,R.Band A u x→R.Band A u y→R.Child x y→P x→P y)
    (b : R.Band A u z) : P z := by
  suffices ∀ k : Nat,∀ x, R.Band A u x → (R.route z).length ≤ (R.route x).length+k →
      R.Under x z → P x → P z from this _ u (R.band_self (b.2 u (R.refl _) b.1))
        (Nat.le_add_left _ _) b.1 hu
  intro k
  induction k with
  | zero =>
    intro x _ l xz px
    exact R.eq_depth xz (Nat.le_antisymm (R.le_depth xz) l) ▸ px
  | succ k ih =>
    intro x a l xz px
    by_cases eq : z=x
    · exact eq.symm ▸ px
    obtain ⟨y,c,yz⟩ := R.first_child xz eq
    have yb := R.band_up b (R.trans a.1 (R.child_above c).1) yz
    exact ih y yb (by have := R.lt_depth (R.child_above c); omega) yz (step _ _ a yb c px)

theorem piece_size {W : List (Fin n)} {K : Nat} (P : R.Pruning W K)
    (all : ∀ x,x∈W) (marked : P.marks ⊆ A) (a : R.Crown A u) :
    (R.piece A u).length ≤ K := by
  obtain ⟨B,hb,ub⟩ := P.cover u (all u) (fun h => a.1 (marked h))
  have sub : R.piece A u ⊆ B := by
    intro x hx
    refine R.band_induction (fun x => x∈B) ub ?_ (mem_vertices.mp hx)
    intro y z c d e yb
    obtain ⟨C,hC,yC,zC⟩ := P.edge y (all y) z (all z) (fun h => R.band_out c (marked h))
      (fun h => R.band_out d (marked h)) (.inl e)
    exact (P.disjoint C hC B hb y yC yb) ▸ zC
  exact Nat.le_trans ((show (R.piece A u).Nodup from nd _).length_le_of_subset sub) (P.small _ hb)

theorem next_down (a : p∈A) (c : R.Child p u) (b : R.Band A u x)
    (e : R.Child x y) (h : y∈A) : R.Next A p y := by
  have up := R.trans b.1 (R.child_above e).1
  refine ⟨a,h,R.above_trans (R.child_above c) up,?_⟩
  intro z za pz zy
  exact b.2 z (R.first_step c pz up zy.1) (R.child_step e zy) za

theorem boundaries (a : p∈A) (c : R.Child p u) (h : R.Boundary A u y) :
    y=p ∨ (R.Next A p y ∧ R.Under u y ∧ ¬R.Child p y) := by
  obtain ⟨ya,x,b,e|e⟩ := h
  · have uy := R.trans b.1 (R.child_above e).1
    refine .inr ⟨R.next_down a c b e ya,uy,?_⟩
    intro f
    have eq := R.parent_unique e f
    exact R.band_out b (eq.symm ▸ a)
  · have eq := R.band_parent b ya e
    subst x
    exact .inl (R.parent_unique e c)

theorem boundaries_small (closed : R.HullClosed A) (h : R.Crown A u) : (R.face A u).length ≤ 2 := by
  obtain ⟨p,a,c⟩ := h.2
  let L := R.face A u
  apply length_two (show L.Nodup from nd _) (fun x => x=p)
  · intro x _ y _ xp yp
    exact xp.trans yp.symm
  · intro x hx y hy xp yp
    obtain ⟨px,ux,_⟩ := (R.boundaries a c (mem_vertices.mp hx)).resolve_left xp
    obtain ⟨py,uy,_⟩ := (R.boundaries a c (mem_vertices.mp hy)).resolve_left yp
    exact R.next_right closed px py (R.child_above c) ux uy

theorem boundary_single (b : R.Band A u x) (d : R.Band A u y) (a : p∈A)
    (e : R.Link p x) (f : R.Link p y) : x=y := by
  rcases e with c|c <;> rcases f with k|k
  · exact (R.band_parent b a c).trans (R.band_parent d a k).symm
  · have eq := R.band_parent b a c
    subst x
    exact False.elim (R.cut_not_in_child c (R.trans d.1 (R.child_above k).1))
  · have eq := R.band_parent d a k
    subst y
    exact False.elim (R.cut_not_in_child k (R.trans b.1 (R.child_above c).1))
  · exact R.parent_unique c k

end BHPT.AtomPrep.ForestRoutes
