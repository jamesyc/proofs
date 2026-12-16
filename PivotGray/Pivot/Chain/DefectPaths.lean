module
public import Pivot.Chain.Transfer

/-!
# Listings owned by defective rows

A defective row either keeps only its ordinary core or incorporates
one matching donated sheet. No defective row is a regular host.
-/
@[expose] public section
namespace Pivot.Defects.Layout
open Detour
variable {Y V : Type} (P : Layout Y V)

/-- The local paths and transfers required at defective rows. -/
structure Pieces : Prop where
  twins : ∀ b y, P.rows y → P.Bad (.A b) y →
    Twin (P.core (.A b) y) (P.block (.A b) y) P.R (P.L y) (P.E y)
      (P.left b y) (P.endpt b y)
  sheets : ∀ b y, P.active (.A b) y →
    Hamilton (P.block (.A b) y) P.R (P.left b y) (P.endpt b y)
  matchA : ∀ b i j, P.active (.A b) i → P.active (.A b) j → P.Q i j →
    P.R (P.left b i) (P.left b j) ∧ P.R (P.endpt b i) (P.endpt b j)
  punctured : ∀ e y, P.rows y → P.Bad (.F e) y →
    Hamilton (P.core (.F e) y) P.R (P.L y) (P.E y)
  clique : ∀ e y, P.active (.F e) y → ∀ x z,
    P.block (.F e) y x → P.block (.F e) y z → x ≠ z →
    Hamilton (P.block (.F e) y) P.R x z
  matchF : ∀ e i j, P.active (.F e) i → P.active (.F e) j → P.Q i j →
    ∀ x z, P.block (.F e) i x → P.block (.F e) i z → x ≠ z →
    ∃ u v, P.block (.F e) j u ∧ P.block (.F e) j v ∧ u ≠ v ∧ P.R x u ∧ P.R v z

variable {P}

theorem Pieces.linkA (p : P.Pieces) (o : P.Orders) {b : Nat} {d g : Y}
    (hd : P.active (.A b) d) (hg : P.active (.A b) g) (q : P.Q d g) :
    Link (P.block (.A b) g) P.R (P.left b d) (P.endpt b d) := by
  obtain ⟨a,z⟩ := p.matchA b d g hd hg q
  exact ⟨_,_,p.sheets b g hg,a,o.sym z⟩

theorem Pieces.linkF (p : P.Pieces) (o : P.Orders) {e : Nat} {g : Y} {x z : V}
    {s : P.Schedule} (req : s.askF g e)
    (hx : P.block (.F e) g x) (hz : P.block (.F e) g z) (ne : x ≠ z) :
    Link (fun v => ∃ y ∈ s.N e g, P.block (.F e) y v) P.R x z := by
  obtain ⟨nd,walk,sub⟩ := (s.groups e).run g
  have act : ∀ y ∈ g::s.N e g, P.active (.F e) y := by
    intro y h
    rcases List.mem_cons.mp h with rfl | h
    · exact ((s.groups e).host _ req).1
    · exact (sub _ h).1
  refine ribbon (P.block (.F e)) _ req nd walk ?_
    (fun i hi => p.clique e i (sub i hi).1)
    (fun i hi j hj => p.matchF e i j (act i hi) (sub j hj).1) hx hz ne
  intro i hi j hj ij v vi vj
  have ai := (sub i hi).1
  have aj := (sub j hj).1
  exact ij (o.unique _ (o.located _ _ ai) _ (o.located _ _ aj) _
    (o.contained _ _ ai _ vi) (o.contained _ _ aj _ vj))

namespace Transfer
variable (t : P.Transfer)

theorem core_only (o : P.Orders) {y : Y} {k : Kind} (bad : P.Bad k y)
    (send : ∀ z, P.block k y z → ∃ g, t.Gift y g z)
    (none_in : ∀ g z, t.Gift g y z → False) (z : V) :
    t.Assigned y z ↔ P.core k y z := by
  constructor
  · rintro (⟨r,n⟩ | ⟨g,h⟩)
    · exact ⟨r,fun b => n (send _ b)⟩
    · exact (none_in g z h).elim
  · rintro ⟨r,n⟩
    exact .inl ⟨r,by rintro ⟨g,h⟩; exact n (t.faulty_out o bad h)⟩

theorem peer (o : P.Orders) {y g : Y} {b : Nat} (m : t.s.M b y g)
    (give : t.gives g b) (z : V) :
    t.Assigned y z ↔ P.core (.A b) y z ∨ P.block (.A b) y z ∨ P.block (.A b) g z := by
  have p := t.s.pairs b
  obtain ⟨ay,_,bad,_,_⟩ := p.edge _ _ m
  have no : ∀ u, t.Gift y u z → False := by
    intro u h
    cases h with
    | @donate c _ _ _ n _ _ =>
      have he := o.identify ((t.s.pairs c).edge _ _ n).2.1 bad
      cases he
      exact p.separate _ _ _ n m
    | @chord c _ _ _ n keep _ =>
      have he := o.identify ((t.s.pairs c).edge _ _ n).1 bad
      cases he
      have he := p.functional _ _ _ n m
      subst u
      exact keep give
    | run h _ =>
      have he := P.bad_unique (t.s.run_host o h).2.2.2.1 bad
      contradiction
  constructor
  · rintro (⟨r,_⟩ | ⟨g',h⟩)
    · by_cases c : P.block (.A b) y z
      · exact .inr (.inl c)
      · exact .inl ⟨r,c⟩
    · obtain ⟨c,e,n,_,bz⟩ := t.faulty_in o bad h
      cases e
      have he := p.functional _ _ _ n m
      subst g'
      exact .inr (.inr bz)
  · rintro (⟨r,_⟩ | b | b)
    · exact .inl ⟨r,by rintro ⟨u,h⟩; exact no _ h⟩
    · exact .inl ⟨o.contained _ _ ay _ b,by rintro ⟨u,h⟩; exact no _ h⟩
    · exact .inr ⟨g,.donate m give b⟩

theorem defectA (o : P.Orders) (localPaths : P.Pieces) {y : Y} {b : Nat}
    (hy : P.rows y) (bad : P.Bad (.A b) y) :
    Hamilton (t.Assigned y) P.R (P.L y) (P.E y) := by
  have p := t.s.pairs b
  have twin := localPaths.twins b y hy bad
  by_cases recv : ∃ g, t.s.M b y g ∧ t.gives g b
  · obtain ⟨g,m,give⟩ := recv
    obtain ⟨ay,ag,_,q,ne⟩ := p.edge _ _ m
    have disj : ∀ z, P.row y z → P.block (.A b) g z → False := by
      intro z r z'
      exact ne (o.unique y hy g (o.located _ _ ag) z r (o.contained _ _ ag _ z'))
    have path := twin.absorb o.sym (localPaths.linkA o ay ag q)
      (fun _ h => h.2) (fun z h => disj z h.1)
      (fun z h => disj z (o.contained _ _ ay _ h))
    exact path.congr (fun z => (t.peer o m give z).symm)
  · apply twin.main.congr
    intro z
    symm
    apply t.core_only o bad
    · intro v hv
      rcases p.cover y (o.occurs _ _ hy bad) bad with ⟨g,m⟩ | ⟨d,m⟩
      · exact ⟨g,.chord m (fun give => recv ⟨g,m,give⟩) hv⟩
      · exact ⟨d,.donate m (.inl bad) hv⟩
    · intro g v h
      obtain ⟨c,eq,m,give,_⟩ := t.faulty_in o bad h
      cases eq
      exact recv ⟨g,m,give⟩

theorem defectF (o : P.Orders) (localPaths : P.Pieces) {y : Y} {e : Nat}
    (hy : P.rows y) (bad : P.Bad (.F e) y) :
    Hamilton (t.Assigned y) P.R (P.L y) (P.E y) := by
  apply (localPaths.punctured e y hy bad).congr
  intro z
  symm
  apply t.core_only o bad
  · intro v hv
    obtain ⟨g,hg⟩ := (t.s.groups e).cover y (o.occurs _ _ hy bad) bad
    exact ⟨g,.run hg hv⟩
  · intro g v h
    obtain ⟨_,eq,_⟩ := t.faulty_in o bad h
    contradiction

end Transfer
end Pivot.Defects.Layout
