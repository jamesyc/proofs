module
public import Pivot.Chain.Schedule

/-!
# Transfer accounting

Every state keeps its row unless a matched sheet or a clique run moves
it to a different row. Each state is transferred at most once. The
resulting sets therefore partition the same vertex set as the original
rows, even with arbitrarily many simultaneous requests.
-/
@[expose] public section
namespace Pivot.Defects.Layout
variable {Y V : Type} {P : Layout Y V}

structure Transfer (P : Layout Y V) where
  s : P.Schedule
  drop : Y → Nat → Prop

namespace Transfer
variable (t : P.Transfer)

/-- A matched peer always donates its sheet; a regular host may instead
keep the sheet and request a chord. -/
def gives (g : Y) (b : Nat) := P.Bad (.A b) g ∨ t.drop g b

inductive Gift : Y → Y → V → Prop where
  | donate {b d g z} : t.s.M b d g → t.gives g b → P.block (.A b) g z → Gift g d z
  | chord {b d g z} : t.s.M b d g → ¬ t.gives g b → P.block (.A b) d z → Gift d g z
  | run {e d g z} : d ∈ t.s.N e g → P.block (.F e) d z → Gift d g z

/-- The enlarged (or diminished) row. -/
def Assigned (g : Y) (z : V) : Prop :=
  (P.row g z ∧ ¬ ∃ y, t.Gift g y z) ∨ ∃ x, t.Gift x g z

theorem gift_info (o : P.Orders) {x y : Y} {z : V} (h : t.Gift x y z) :
    P.rows x ∧ P.rows y ∧ P.row x z ∧ x ≠ y := by
  cases h with
  | @donate b d g z m _ hz =>
    obtain ⟨hd,hg,_,_,ne⟩ := (t.s.pairs b).edge _ _ m
    exact ⟨o.located _ _ hg,o.located _ _ hd,o.contained _ _ hg _ hz,Ne.symm ne⟩
  | @chord b d g z m _ hz =>
    obtain ⟨hd,hg,_,_,ne⟩ := (t.s.pairs b).edge _ _ m
    exact ⟨o.located _ _ hd,o.located _ _ hg,o.contained _ _ hd _ hz,ne⟩
  | run h hz =>
    obtain ⟨_,hg,hd,_,ne⟩ := t.s.run_host o h
    exact ⟨o.located _ _ hd,o.located _ _ hg,o.contained _ _ hd _ hz,ne⟩

theorem gift_unique (o : P.Orders) {x y w : Y} {z : V}
    (h : t.Gift x y z) (k : t.Gift x w z) : y = w := by
  cases h with
  | @donate b d g z m _ hz =>
    have hg := ((t.s.pairs b).edge _ _ m).2.1
    cases k with
    | @donate c e _ _ n _ cz =>
      have be := o.sheets _ _ _ _ hz cz
      subst c
      exact (t.s.pairs b).injective _ _ _ m n
    | @chord c e _ _ n _ cz =>
      have be := o.sheets _ _ _ _ hz cz
      subst c
      exact ((t.s.pairs b).separate _ _ _ m n).elim
    | run h _ =>
      have he := o.identify hg (t.s.run_host o h).2.2.2.1
      contradiction
  | @chord b d g z m _ hz =>
    have hd := ((t.s.pairs b).edge _ _ m).1
    cases k with
    | @donate c e _ _ n _ cz =>
      have be := o.sheets _ _ _ _ hz cz
      subst c
      exact ((t.s.pairs b).separate _ _ _ n m).elim
    | @chord c e _ _ n _ cz =>
      have be := o.sheets _ _ _ _ hz cz
      subst c
      exact (t.s.pairs b).functional _ _ _ m n
    | run h _ =>
      have he := o.identify hd (t.s.run_host o h).2.2.2.1
      contradiction
  | @run e d g z m _ =>
    have bad := (t.s.run_host o m).2.2.2.1
    cases k with
    | @donate b _ _ _ n _ _ =>
      have he := o.identify ((t.s.pairs b).edge _ _ n).2.1 bad
      contradiction
    | @chord b _ _ _ n _ _ =>
      have he := o.identify ((t.s.pairs b).edge _ _ n).1 bad
      contradiction
    | @run f _ _ _ n _ =>
      have he := P.bad_unique bad (t.s.run_host o n).2.2.2.1
      cases he
      exact (t.s.groups e).unique _ _ _ m n

theorem assigned_unique (o : P.Orders) {x y : Y} {z : V}
    (hx : P.rows x) (hy : P.rows y) (a : t.Assigned x z) (b : t.Assigned y z) : x = y := by
  rcases a with ⟨ra,na⟩ | ⟨i,mi⟩ <;> rcases b with ⟨rb,nb⟩ | ⟨j,mj⟩
  · exact o.unique _ hx _ hy _ ra rb
  · obtain ⟨hj,_,rj,_⟩ := t.gift_info o mj
    have e := o.unique _ hx _ hj _ ra rj
    subst j
    exact (na ⟨_,mj⟩).elim
  · obtain ⟨hi,_,ri,_⟩ := t.gift_info o mi
    have e := o.unique _ hy _ hi _ rb ri
    subst i
    exact (nb ⟨_,mi⟩).elim
  · obtain ⟨hi,_,ri,_⟩ := t.gift_info o mi
    obtain ⟨hj,_,rj,_⟩ := t.gift_info o mj
    have e := o.unique _ hi _ hj _ ri rj
    subst j
    exact t.gift_unique o mi mj

theorem cover (o : P.Orders) (z : V) :
    (∃ y, P.rows y ∧ t.Assigned y z) ↔ (∃ y, P.rows y ∧ P.row y z) := by
  constructor
  · rintro ⟨g,hg,⟨r,_⟩ | ⟨i,m⟩⟩
    · exact ⟨g,hg,r⟩
    · obtain ⟨hi,_,ri,_⟩ := t.gift_info o m
      exact ⟨i,hi,ri⟩
  · rintro ⟨g,hg,r⟩
    by_cases h : ∃ i, t.Gift g i z
    · obtain ⟨i,m⟩ := h
      exact ⟨i,(t.gift_info o m).2.1,.inr ⟨g,m⟩⟩
    · exact ⟨g,hg,.inl ⟨r,h⟩⟩

theorem faulty_out (o : P.Orders) {x y : Y} {k : Kind} {z : V}
    (bad : P.Bad k x) (h : t.Gift x y z) : P.block k x z := by
  cases h with
  | @donate b _ _ _ m _ hz =>
    rw [← o.identify ((t.s.pairs b).edge _ _ m).2.1 bad]
    exact hz
  | @chord b _ _ _ m _ hz =>
    rw [← o.identify ((t.s.pairs b).edge _ _ m).1 bad]
    exact hz
  | run h hz =>
    rw [← o.identify (t.s.run_host o h).2.2.1 bad]
    exact hz

theorem faulty_in (o : P.Orders) {x y : Y} {k : Kind} {z : V}
    (bad : P.Bad k y) (h : t.Gift x y z) :
    ∃ b, k = .A b ∧ t.s.M b y x ∧ t.gives x b ∧ P.block (.A b) x z := by
  cases h with
  | @donate b _ _ _ m give hz =>
    exact ⟨b,(o.identify ((t.s.pairs b).edge _ _ m).1 bad).symm,m,give,hz⟩
  | @chord b _ _ _ m keep _ =>
    have he := o.identify ((t.s.pairs b).edge _ _ m).2.1 bad
    exact (keep (.inl (he.symm ▸ bad))).elim
  | run h _ => exact (P.regular_not_bad (t.s.run_host o h).1 bad).elim

end Transfer
end Pivot.Defects.Layout
