module
public import BHPT.PinDyadicPlan

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

variable {l r m v g : Nat} {α : Type}

theorem radius_widen {R : α→α→Prop} {a b : Nat} (h : a≤b) {x y : α}
    (w : Within R a x y) : Within R b x y := by
  obtain ⟨L,p,d⟩ := w
  exact ⟨L,p,Nat.le_trans d h⟩

/-- Radius on unordered name pairs, allowing either coordinate
matching. This uses a maximum of coordinate distances (a harmless
coarsening of sum-distance for the manuscript’s separation). -/
def PairWithin (R : α→α→Prop) (d : Nat) (a b : α×α) : Prop :=
  (Within R d a.1 b.1 ∧ Within R d a.2 b.2) ∨
  (Within R d a.1 b.2 ∧ Within R d a.2 b.1)

theorem pair_self (R : α→α→Prop) (d : Nat) (a : α×α) : PairWithin R d a a :=
  .inl ⟨radius_self _ _ _,radius_self _ _ _⟩

theorem pair_join {R : α→α→Prop} {a b c : α×α} {d e : Nat}
    (p : PairWithin R d a b) (q : PairWithin R e b c) : PairWithin R (d+e) a c := by
  rcases p with p|p <;> rcases q with q|q
  · exact .inl ⟨radius_join p.1 q.1,radius_join p.2 q.2⟩
  · exact .inr ⟨radius_join p.1 q.1,radius_join p.2 q.2⟩
  · exact .inr ⟨radius_join p.1 q.2,radius_join p.2 q.1⟩
  · exact .inl ⟨radius_join p.1 q.2,radius_join p.2 q.1⟩

structure PinName (v g : Nat) where
  host : Fin v
  tip : Fin v
  guest : Fin g
  distinct : host≠tip

abbrev Name (v g : Nat) := Sum (Fin v) (Fin g)

def PinName.pair (a : PinName v g) : Name v g×Name v g := (.inl a.host,.inl a.tip)

def PinName.guestPair (a : PinName v g) : Name v g×Name v g := (.inr a.guest,.inl a.tip)

def samePhysical (a b : PinName v g) : Prop :=
  (a.host=b.host ∧ a.tip=b.tip) ∨ (a.host=b.tip ∧ a.tip=b.host)

def sameSlot (a b : PinName v g) : Prop := a.guest=b.guest ∧ a.tip=b.tip

structure PinProjection (lines : Fin m→PinColor.Line l r) (v g : Nat) where
  token : Fin m→PinName v g
  incidence : Name v g→Name v g→Prop
  symmetric : ∀ {x y},incidence x y→incidence y x
  pin_incidence : ∀ x,incidence (.inl (token x).host) (.inr (token x).guest)
  physical_exact : ∀ {x y},(lines x).1=(lines y).1→samePhysical (token x) (token y)
  slot_exact : ∀ {x y},(lines x).2=(lines y).2→sameSlot (token x) (token y)

theorem PinProjection.local_step {lines : Fin m→PinColor.Line l r} (P : PinProjection lines v g)
    {x y : Fin m} (z : possibleClash lines x y) :
    PairWithin P.incidence 2 (P.token x).pair (P.token y).pair := by
  rcases z.2 with a|b
  · rcases P.physical_exact a with ⟨e,f⟩|⟨e,f⟩
    · simp only [PinName.pair,e,f]
      exact pair_self _ _ _
    · unfold PairWithin PinName.pair
      simp only [e,f]
      exact .inr ⟨radius_self _ _ _,radius_self _ _ _⟩
  · obtain ⟨e,f⟩ := P.slot_exact b
    have k := P.pin_incidence x
    have k' := P.symmetric (P.pin_incidence y)
    rw [←e] at k'
    unfold PairWithin PinName.pair
    simp only [f]
    exact .inl ⟨⟨[.inr (P.token x).guest,.inl (P.token y).host],⟨k,k',rfl⟩,by simp⟩,
      radius_self _ _ _⟩

/-- Every ground-copy path really moves the two name coordinates
only bounded distance in the fixed hub incidence graph. -/
theorem PinProjection.local_path {lines : Fin m→PinColor.Line l r} (P : PinProjection lines v g)
    {x y : Fin m} {L : List (Fin m)} (w : Trajectory (possibleClash lines) x y L) :
    PairWithin P.incidence (2*L.length) (P.token x).pair (P.token y).pair := by
  induction L generalizing x with
  | nil =>
    have eq : x=y := w
    subst x
    exact pair_self _ _ _
  | cons z L ih =>
    have near := pair_join (P.local_step w.1) (ih w.2)
    have E : 2+2*L.length=2*(z::L).length := by simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    exact E ▸ near

theorem PinProjection.read_cone {lines : Fin m→PinColor.Line l r} (P : PinProjection lines v g)
    {x y : Fin m} {d : Nat} (w : Within (possibleClash lines) d x y) :
    PairWithin P.incidence (2*d) (P.token x).pair (P.token y).pair := by
  obtain ⟨L,p,h⟩ := w
  have q := P.local_path p
  have t := Nat.mul_le_mul_left 2 h
  exact q.elim (fun a => .inl ⟨radius_widen t a.1,radius_widen t a.2⟩)
    (fun a => .inr ⟨radius_widen t a.1,radius_widen t a.2⟩)

end BHPT.AtomPrep.PinMerge
