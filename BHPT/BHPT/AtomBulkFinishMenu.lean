module
public import BHPT.AtomBulkFinishColors
public import BHPT.AtomBulkFinishRooted

@[expose] public section

/-! # The actual two books of tuples

Each request has the same root label, rooted orientation, local
tree and static geometric fence in the ordinary and reserve books.
The reserve book differs only by using backup ink everywhere.
No distribution, table of fractional weights, or bound on the
ratio of the two realized stock totals is requested as input.
-/
namespace BHPT.AtomPrep
open Coins Binary Nibble BulkPattern
variable {v g c j r K : Nat} {p α ρ : Rat} {S : AtomTemplate v g}

theorem TrialBounds.nonneg {E : EdgeLaw v} (B : TrialBounds E p) : 0≤p := by
  let x : Fin v := ⟨0,B.order_pos⟩
  exact Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt ((E.orient true).first_pos x))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr B.order_pos)))) (B.point true x)

def RootedBulk.ideal (R : RootedBulk S) {E : EdgeLaw v} (B : TrialBounds E p)
    (free : 0<S.free) : BulkPrior v S.free where
  mass := BulkPrior.point (R.actualSteps B)
  cap := p^(R.actualSteps B).length
  cap0 := Rat.pow_nonneg B.nonneg
  interval := BulkPrior.point_interval B.nonneg _
  total := by
    have a := (BulkPrior.ofSteps (R.actualSteps B) B.nonneg).total
    change ((labelTuples v (R.actualSteps B).length).map (BulkPrior.point (R.actualSteps B))).sum=1 at a
    rwa [R.actual_length B free] at a

namespace PinMerge

structure BulkInk (c : Nat) where
  ordinarySlot : Fin c
  ordinaryEdge : Fin c
  secondary : Fin c
  backupSlot : Fin c
  backupEdge : Fin c
  fresh : ordinarySlot≠backupSlot
  paid : ordinaryEdge≠backupEdge
  direct : secondary≠backupEdge

def BulkInk.slot (I : BulkInk c) (reserve : Bool) : Fin c :=
  if reserve then I.backupSlot else I.ordinarySlot

def BulkInk.edge (I : BulkInk c) (R : RootedBulk S) (reserve : Bool)
    (t : LocalEdge S) : Fin c :=
  if reserve then I.backupEdge else
    if t.high.val<S.free ∨ t.high.val=S.free+R.primary then I.ordinaryEdge else I.secondary

variable {P : BulkPaint v g c} {I : BulkInk c} {home : Fin g→Fin v→Prop}
  {Q : BulkGround home r} {F : Fin j→AtomTemplate v g}

structure InkSupply (P : BulkPaint v g c) (I : BulkInk c) (Q : BulkGround home r)
    (ρ : Rat) : Prop where
  fresh : ∀ i y,y∉Q.banned (.inr i)→
    ∀ a,a=I.ordinarySlot ∨ a=I.backupSlot→ρ≤P.density (guestSlotPort i y,a)
  edge : ∀ y z,y∉Q.banned (.inl z)→∀ ne : y≠z,
    ∀ a,a=I.ordinaryEdge ∨ a=I.secondary ∨ a=I.backupEdge→
      ρ≤P.density (physicalPort (Edge.ofDistinct y z ne),a)

theorem InkSupply.floors (U : InkSupply P I Q ρ) (R : RootedBulk S) (aux : Bool) :
    BulkFloors P Q S (fun _ => I.slot aux) (I.edge R aux) ρ where
  fresh _ y far := U.fresh _ y far _ (by cases aux <;> simp [BulkInk.slot])
  pair t _ y z far ne := U.edge y z far ne _ (by
    unfold BulkInk.edge
    split
    · exact .inr (.inr rfl)
    · split
      · exact .inl rfl
      · exact .inr (.inl rfl))

structure BulkLocal (S : AtomTemplate v g) (P : BulkPaint v g c)
    (I : BulkInk c) (home : Fin g→Fin v→Prop) (r : Nat) (p ρ : Rat) where
  root : RootedBulk S
  source : EdgeLaw v
  trials : TrialBounds source p
  positive : 0<S.free
  incident : S.freeIncident
  injective : ∀ i k,S.anchor i=S.anchor k→i=k
  ground : BulkGround home r
  rate : 0<ρ
  supply : InkSupply P I ground ρ

namespace BulkLocal

variable (L : BulkLocal S P I home r p ρ)

noncomputable def book (aux : Bool) : BulkMenu S P where
  order := L.trials.order_pos
  positive := L.positive
  incident := L.incident
  slot _ := I.slot aux
  edge := I.edge L.root aux
  mask := (L.ground.exclusions S).pass
  ideal := L.root.ideal L.trials L.positive
  rate := ρ
  rate0 := L.rate
  room := (L.supply.floors _ aux).room _ _

theorem fence (aux : Bool) : (L.book aux).Static (L.ground.exclusions S) :=
  L.ground.static (fun _ => rfl) L.injective

theorem calibration (aux : Bool) (α1 : 1≤α) (cap : (v:Rat)*p≤α)
    (rank : S.free≤K) : (L.book aux).Calibrated K α ρ :=
  (L.book aux).calibrated_steps _ L.trials.nonneg (L.root.actual_length _ L.positive)
    rfl _ _ α1 cap rank Rat.le_refl

def rule (aux : Bool) (cap : (v:Rat)*p≤α) : BulkRules (L.book aux) α where
  p := p
  lo := L.trials.nonneg
  cap := cap
  steps := L.root.actualSteps L.trials
  size := L.root.actual_length _ L.positive
  prior := rfl

theorem first_charge (st : BulkStatus v g) (σ : BulkTape v g c)
    (n : Nat) (y : Fin v) :
    (L.book false).primaryFactor st σ L.root n y =
      if a : 0<S.fixed then
        if n+1=S.free then edgeFactor P st σ I.ordinaryEdge y
          (S.anchor (L.root.primaryIndex a)) else 1
      else 1 := by
  unfold BulkMenu.primaryFactor
  by_cases a : 0<S.fixed
  · rw [dite_eq_left a,dite_eq_left a]
    have h := (L.root.first_ok a).2.1
    have t : (L.book false).edge (L.root.firstEdge a)=I.ordinaryEdge :=
      ite_eq_left (Or.inr h)
    rw [t]
  · rw [dite_eq_right a,dite_eq_right a]

end BulkLocal

noncomputable def localBook (L : ∀ a,BulkLocal (F a) P I home r p ρ)
    (aux : Bool) : BulkProgram F P := ⟨fun a => (L a).book aux⟩

noncomputable def localPalette (L : ∀ a,BulkLocal (F a) P I home r p ρ) :
    BulkPalette (localBook L false) (localBook L true) where
  reserveSlot := I.backupSlot
  reserveEdge := I.backupEdge
  mainSlot _ _ := I.fresh
  mainEdge a e _ := by
    change I.edge (L a).root false e≠I.backupEdge
    simp only [BulkInk.edge,Bool.false_eq_true,ite_false]
    split
    · exact I.paid
    · exact I.direct
  backupSlot _ _ := rfl
  backupEdge _ _ _ := rfl

end PinMerge
end BHPT.AtomPrep
