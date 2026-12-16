module
public import Pivot.Chain.DefectPaths

/-!
# Regular hosts

A host chooses which of the matched A sheets to donate. A single
route records all kept chords and all horizontal marks. The other
vertices of the regular row are never moved.
-/
@[expose] public section
namespace Pivot.Defects.Layout
open Detour
variable {Y V : Type} (P : Layout Y V)

/-- After deletion, only the retained A requests and all F requests
need cuts in a common listing. -/
def Need (A F drop : Nat → Prop) : Kind → Prop
  | .A b => A b ∧ ¬ drop b
  | .F e => F e

def Body (g : Y) (A drop : Nat → Prop) (v : V) :=
  P.row g v ∧ ¬ ∃ b, A b ∧ drop b ∧ P.block (.A b) g v

def Hook (g : Y) : Kind → V → V → Prop
  | .A b, x, y => (x = P.left b g ∧ y = P.endpt b g) ∨
      (y = P.left b g ∧ x = P.endpt b g)
  | .F e, x, y => P.block (.F e) g x ∧ P.block (.F e) g y ∧ x ≠ y

def Hosting (g : Y) (A F drop : Nat → Prop) (u v : V) : Prop :=
  ∃ p q : Subtype (Need A F drop) → V, Route (P.Body g A drop) P.R u v p q ∧
    (∀ i, P.Hook g i.val (p i) (q i)) ∧
    (∀ i j, p i = p j → q i = q j → i = j)

/-- Requests are local: the host need only know that an adjacent
defect exists with the indicated label, and that this label is active. -/
def Requests (g : Y) (A F : Nat → Prop) : Prop :=
  (∀ b, A b → P.active (.A b) g ∧ ∃ d, P.active (.A b) d ∧ P.Bad (.A b) d ∧ P.Q d g) ∧
  (∀ e, F e → P.active (.F e) g ∧ ∃ d, P.active (.F e) d ∧ P.Bad (.F e) d ∧ P.Q g d)

def Hosts : Prop :=
  ∀ g, P.rows g → P.Regular g → ∀ A F, P.Requests g A F →
  ∃ drop, (g ≠ P.last → P.Hosting g A F drop (P.L g) (P.E g)) ∧
    (g = P.last → P.Hosting g A F drop (P.L g) P.goal ∧
        P.Hosting g A F drop (P.E g) P.goal)

namespace Transfer
variable {P} (t : P.Transfer)

def Extra (g : Y) (k : Kind) (z : V) : Prop :=
  ∃ d, t.Gift d g z ∧ P.Bad k d

def Req (g : Y) := Need (t.s.askA g) (t.s.askF g) (t.drop g)

theorem regular_out (o : P.Orders) {g : Y} (reg : P.Regular g) (z : V) :
    (∃ d, t.Gift g d z) ↔
      ∃ b, t.s.askA g b ∧ t.drop g b ∧ P.block (.A b) g z := by
  constructor
  · rintro ⟨d,h⟩
    cases h with
    | donate m give hz =>
      exact ⟨_,⟨_,m⟩,give.resolve_left (P.regular_not_bad reg),hz⟩
    | @chord b _ _ _ m _ _ =>
      exact (P.regular_not_bad reg ((t.s.pairs b).edge _ _ m).2.2.1).elim
    | run h _ => exact (P.regular_not_bad reg (t.s.run_host o h).2.2.2.1).elim
  · rintro ⟨b,⟨d,m⟩,give,hz⟩
    exact ⟨d,.donate m (.inr give) hz⟩

theorem regular_in (o : P.Orders) {g : Y} (reg : P.Regular g) (z : V) :
    (∃ d, t.Gift d g z) ↔ ∃ i : Subtype (t.Req g), t.Extra g i.val z := by
  constructor
  · rintro ⟨d,h⟩
    cases h with
    | @donate b _ _ _ m _ _ =>
      exact (P.regular_not_bad reg ((t.s.pairs b).edge _ _ m).2.2.1).elim
    | @chord b _ _ _ m keep hz =>
      exact ⟨⟨.A b,⟨⟨d,m⟩,fun h => keep (.inr h)⟩⟩,d,.chord m keep hz,
        ((t.s.pairs b).edge _ _ m).2.2.1⟩
    | @run e _ _ _ h hz =>
      exact ⟨⟨.F e,fun eq => by change t.s.N e g = [] at eq; simp [eq] at h⟩,
        d,.run h hz,(t.s.run_host o h).2.2.2.1⟩
  · rintro ⟨_,d,h,_⟩; exact ⟨d,h⟩

theorem extra_A (o : P.Orders) {g d : Y} {b : Nat} (reg : P.Regular g)
    (m : t.s.M b d g) (keep : ¬t.drop g b) :
    t.Extra g (.A b) = P.block (.A b) d := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,h,bad⟩
    cases h with
    | @donate c _ _ _ n _ _ =>
      exact (P.regular_not_bad reg ((t.s.pairs c).edge _ _ n).2.2.1).elim
    | @chord c _ _ _ n _ hz =>
      have e := o.identify ((t.s.pairs c).edge _ _ n).1 bad
      cases e
      have eq := (t.s.pairs b).injective _ _ _ n m
      subst i
      exact hz
    | run h _ =>
      have eq := P.bad_unique bad (t.s.run_host o h).2.2.2.1
      contradiction
  · intro hz
    exact ⟨d,.chord m (fun h => h.elim (P.regular_not_bad reg) keep) hz,
      ((t.s.pairs b).edge _ _ m).2.2.1⟩

theorem extra_F (o : P.Orders) (g : Y) (e : Nat) :
    t.Extra g (.F e) = fun z => ∃ d ∈ t.s.N e g, P.block (.F e) d z := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,h,bad⟩
    cases h with
    | @donate c _ _ _ n _ _ =>
      have he := o.identify ((t.s.pairs c).edge _ _ n).2.1 bad
      contradiction
    | @chord c _ _ _ n _ _ =>
      have he := o.identify ((t.s.pairs c).edge _ _ n).1 bad
      contradiction
    | run h hz =>
      have eq := P.bad_unique bad (t.s.run_host o h).2.2.2.1
      cases eq
      exact ⟨i,h,hz⟩
  · rintro ⟨d,h,hz⟩
    exact ⟨d,.run h hz,(t.s.run_host o h).2.2.2.1⟩

theorem insert (o : P.Orders) (p : P.Pieces) {g : Y} (reg : P.Regular g)
    (i : Subtype (t.Req g)) {x y : V} (mark : P.Hook g i.val x y) :
    Link (t.Extra g i.val) P.R x y := by
  obtain ⟨i,req⟩ := i
  cases i with
  | A b =>
    obtain ⟨⟨d,m⟩,keep⟩ := req
    change Link (t.Extra g (.A b)) _ _ _
    rw [t.extra_A o reg m keep]
    obtain ⟨hd,hg,_,q,_⟩ := (t.s.pairs b).edge _ _ m
    have link := p.linkA o hg hd (o.row_sym q)
    rcases mark with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact link
    · exact link.rev o.sym
  | F e =>
    change Link (t.Extra g (.F e)) _ _ _
    rw [t.extra_F o]
    exact p.linkF o (s := t.s) req mark.1 mark.2.1 mark.2.2

theorem regular_path (o : P.Orders) (pieces : P.Pieces) {g : Y} (hg : P.rows g)
    (reg : P.Regular g) {u v : V}
    (host : P.Hosting g (t.s.askA g) (t.s.askF g) (t.drop g) u v) :
    Hamilton (t.Assigned g) P.R u v := by
  obtain ⟨p,q,route,marks,sep⟩ := host
  let T : Subtype (t.Req g) → V → Prop := fun i => t.Extra g i.val
  have fam : Family (P.Body g (t.s.askA g) (t.drop g)) P.R p q T := by
    refine ⟨sep,?_,?_,fun i => t.insert o pieces reg i (marks i)⟩
    · rintro z hz i ⟨d,h,_⟩
      obtain ⟨hd,_,r,ne⟩ := t.gift_info o h
      exact ne (o.unique _ hd _ hg _ r hz.1)
    · rintro i j z ⟨a,h,ba⟩ ⟨b,k,bb⟩
      obtain ⟨ha,_,ra,_⟩ := t.gift_info o h
      obtain ⟨hb,_,rb,_⟩ := t.gift_info o k
      have eq := o.unique _ ha _ hb _ ra rb
      subst b
      exact Subtype.ext (P.bad_unique ba bb)
  apply (route.splice fam).congr
  intro z
  unfold Assigned
  rw [t.regular_out o reg,t.regular_in o reg]
  rfl

end Transfer
/-- The simultaneous gluing argument. The same assignment of donated
sheets is used for both possible orientations at the final row. -/
theorem assemble {P : Layout Y V} (o : P.Orders) (pieces : P.Pieces)
    (hosts : P.Hosts) {first : Y} (main : Hamilton P.rows P.Q first P.last) :
    Hamilton (fun v => ∃ y, P.rows y ∧ P.row y v) P.R (P.L first) P.goal := by
  obtain ⟨s⟩ := o.schedule
  have chosen : ∀ g, ∃ drop, P.rows g → P.Regular g →
      (g ≠ P.last → P.Hosting g (s.askA g) (s.askF g) drop (P.L g) (P.E g)) ∧
      (g = P.last → P.Hosting g (s.askA g) (s.askF g) drop (P.L g) P.goal ∧
        P.Hosting g (s.askA g) (s.askF g) drop (P.E g) P.goal) := by
    intro g
    by_cases reg : P.rows g ∧ P.Regular g
    · obtain ⟨drop,r⟩ := hosts g reg.1 reg.2 (s.askA g) (s.askF g)
        ⟨fun _ => s.askA_info,fun _ => s.askF_info⟩
      exact ⟨drop,fun _ _ => r⟩
    · exact ⟨fun _ => False,fun h e => (reg ⟨h,e⟩).elim⟩
  let t : P.Transfer := ⟨s,fun g => Classical.choose (chosen g)⟩
  have last := main.ends.2
  have ends := (Classical.choose_spec (chosen P.last) last o.final).2 rfl
  have plan : Weave.Plan P.rows P.Q P.last t.Assigned P.R P.L P.E (fun v => v = P.goal) := by
    refine ⟨fun _ hx _ hy ne _ a b => ne (t.assigned_unique o hx hy a b),?_,
      ⟨P.goal,rfl,t.regular_path o pieces last o.final ends.1⟩,
      ⟨P.goal,rfl,t.regular_path o pieces last o.final ends.2⟩,o.seamL,o.seamE⟩
    intro y hy notLast
    cases h : P.defect y with
    | none =>
      exact t.regular_path o pieces hy h
        ((Classical.choose_spec (chosen y) hy h).1 notLast)
    | some k =>
      cases k with
      | A b => exact t.defectA o pieces hy (b := b) h
      | F e => exact t.defectF o pieces hy (e := e) h
  exact (plan.weave_to o.sym main).congr (t.cover o)

end Pivot.Defects.Layout
