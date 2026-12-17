module
public import BHPT.AtomBulkFinishTipRole

@[expose] public section

/-! # Price the two different kinds of erased ordinary roles

At a fixed target tuple the earlier-neighbour check depends only on
the history before the source is sampled. A near *later* anchor must
instead be treated as a deletion. For nonnegative coefficients either
erasure helps the upper bound.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern
variable {v g c r K D b : Nat} {S : AtomTemplate v g} {home : Fin g→Fin v→Prop}
  {P : BulkPaint v g c} {I : BulkInk c} {α ρ : Rat} {A : PublicBulk P K D b r α ρ}
  {J : BulkMenu S P} {st : BulkStatus v g} {σ : BulkTape v g c}

namespace BulkGround
variable (Q : BulkGround home r)

/-- These are the only compatibility constraints independent of
all committed primary/secondary labels and of the source's parents. -/
def common (i : Fin g) (X : Trace v) : Prop :=
  (∀ y∈X,y∉Q.banned (.inr i)) ∧ X.Pairwise (fun y z => y∉Q.banned (.inl z))

def clear (X : Trace v) (u : Fin v) : Prop :=
  ∀ y∈X,y∉Q.banned (.inl u)

def front (R : RootedBulk S) (X : Trace v) : Prop :=
  ∀ a : 0<S.fixed,Q.clear X (S.anchor (R.primaryIndex a))

def later (R : RootedBulk S) (X : Trace v) : Prop :=
  ∀ t : Fin S.fixed,t.val≠R.primary→Q.clear X (S.anchor t)

theorem fixed_split (R : RootedBulk S) (X : Trace v) :
    (∀ t : Fin S.fixed,Q.clear X (S.anchor t)) ↔ Q.front R X ∧ Q.later R X := by
  constructor
  · exact fun h => ⟨fun _ => h _,fun t _ => h t⟩
  · intro p t
    by_cases eq : t.val=R.primary
    · have a := p.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
      rwa [show R.primaryIndex (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)=t from Fin.ext eq.symm] at a
    exact p.2 t eq

theorem clearance (S : AtomTemplate v g) (X : Trace v) :
    (Q.exclusions S).pass X=true ↔ Q.common S.guest X ∧ ∀ t : Fin S.fixed,Q.clear X (S.anchor t) := by
  rw [BulkBlock.spec]
  constructor
  · rintro ⟨a,p⟩
    refine ⟨⟨fun y m u => a y m (List.mem_flatMap.mpr
      ⟨.inr S.guest,List.mem_cons_self ..,u⟩),p⟩,?_⟩
    intro t y m u
    exact a y m (List.mem_flatMap.mpr
      ⟨.inl (S.anchor t),List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨_,List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩,rfl⟩),u⟩)
  · rintro ⟨⟨a,p⟩,t⟩
    refine ⟨?_,p⟩
    intro y m u
    obtain ⟨z,hz,gone⟩ := List.mem_flatMap.mp u
    rcases List.mem_cons.mp hz with rfl|rest
    · exact a y m gone
    obtain ⟨w,q,rfl⟩ := List.mem_map.mp rest
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp q
    exact t i y m gone

theorem reverse_clear (X : Trace v) (u : Fin v) :
    Q.clear X u ↔ u∉X.flatMap (fun y => Q.banned (.inl y)) := by
  constructor
  · intro p m
    obtain ⟨y,yx,w⟩ := List.mem_flatMap.mp m
    exact p y yx (Q.flip _ _ w)
  · intro p y yx w
    exact p (List.mem_flatMap.mpr ⟨y,yx,Q.flip _ _ w⟩)

end BulkGround

def priorFar (home : Fin g→Fin v→Prop) (r : Nat) (prior X : Trace v) : Prop :=
  ∀ u∈prior,∀ y∈X,¬Within (hubIncidence home) r (.inl u) (.inl y)

theorem SparsePalette.earlier_split (F : SparsePalette v g) (H : List (HubPlacement v g))
    (r : Nat) (prior X : Trace v) (R : RootedBulk S) :
    (((F.withEarlier H r prior).ground H r).exclusions S).pass X=true ↔
      (F.ground H r).common S.guest X ∧ priorFar (rosterHome H) r prior X ∧
      (F.ground H r).front R X ∧ (F.ground H r).later R X := by
  rw [BulkGround.clearance,←BulkGround.fixed_split]
  let Q := F.ground H r
  let Q' := (F.withEarlier H r prior).ground H r
  have e (y : Fin v) : y∈Q'.banned (.inr S.guest) ↔
      y∈Q.banned (.inr S.guest) ∨
      ∃ u∈prior,Within (hubIncidence (rosterHome H)) r (.inl u) (.inl y) := by
    simp only [Q,Q',ground,withEarlier,List.mem_append,List.mem_flatMap,in_bulk_ball]
    exact or_assoc.symm
  change Q'.common S.guest X ∧ (∀ t : Fin S.fixed,Q.clear X (S.anchor t)) ↔ _
  constructor
  · rintro ⟨⟨a,p⟩,t⟩
    exact ⟨⟨fun y m h => a y m ((e y).mpr (.inl h)),p⟩,
      fun u m y n h => a y n ((e y).mpr (.inr ⟨u,m,h⟩)),t⟩
  · rintro ⟨⟨a,p⟩,b,t⟩
    refine ⟨⟨?_,p⟩,t⟩
    intro y m gone
    rcases (e y).mp gone with h|⟨u,n,h⟩
    · exact a y m h
    · exact b u n y m h

theorem PublicBulk.active_mask (m : A.Active st σ J) (X : Trace v) :
    A.admits J X=J.mask X :=
  ((A.mask J.item m.1).mask X).symm

/-- An interval with an additional charge that only a signed test
or a lower estimate has to pay. This is stable under regrouping. -/
structure BulkDeviation (value price omission : Rat) (positive : Prop) : Prop where
  both : Box value (price+omission)
  upper : positive → value≤price

namespace BulkDeviation
variable {a b p q l m : Rat} {P Q : Prop}

theorem within (hl : 0≤l) (h : Box a p) : BulkDeviation a p l P :=
  ⟨h.weaken (by grind),fun _ => h.2⟩

theorem add (a₁ : BulkDeviation a p l P) (b₁ : BulkDeviation b q m Q) :
    BulkDeviation (a+b) (p+q) (l+m) (P ∧ Q) := by
  constructor
  · have h := a₁.both.add b₁.both
    rwa [show p+l+(q+m)=p+q+(l+m) by grind] at h
  · exact fun h => rat_add_le (a₁.upper h.1) (b₁.upper h.2)

theorem sum {ι : Type} (Y : List ι) (f p l : ι→Rat) (positive : ι→Prop)
    (h : ∀ u∈Y,BulkDeviation (f u) (p u) (l u) (positive u)) :
    BulkDeviation (Y.map f).sum (Y.map p).sum (Y.map l).sum (∀ u∈Y,positive u) := by
  constructor
  · rw [←rat_sum_map_add]
    exact sum_box Y f _ (fun u m => (h u m).both)
  · exact fun ok => rat_sum_map_le Y f p (fun u m => (h u m).upper (ok u m))

theorem weaken (a₁ : BulkDeviation a p l P) (hp : p≤q) (hl : l≤m)
    (good : Q→P) : BulkDeviation a q m Q :=
  ⟨a₁.both.weaken (rat_add_le hp hl),fun h => Rat.le_trans (a₁.upper (good h)) hp⟩

/-- The ideal term erased at the end is nonnegative. Its full value
is charged for a signed row, but is never charged to the upper side
of a row with nonnegative coefficients. -/
theorem omission (ha : Box a p) (hb : 0≤b) (high : b≤q) :
    BulkDeviation (a*(0-b)) 0 (p*q) (0≤a) := by
  have u := ha.mul (show Box (0-b) q from ⟨by grind,by grind⟩)
  refine ⟨by rwa [Rat.zero_add],fun pos => ?_⟩
  have a0 := Rat.mul_nonneg pos hb
  grind

end BulkDeviation
end BHPT.AtomPrep.PinMerge
