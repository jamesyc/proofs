module
public import BHPT.AtomBulkFinishDoorPlain

@[expose] public section

/-! # Actual finite value arrays on a single guest or host

Weights may depend on which original free vertex occupies a token
and on the host simultaneously.  They are fixed before the call to
the matching theorem, not adapted to its output. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern Decomp AtomDecomposition
variable {v g c j K : Nat} {S : Fin j→AtomTemplate v g}
    {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

inductive Stripe (v g : Nat)
  | row (i : Fin g)
  | column (y : Fin v)

namespace Stripe
def sites : Stripe v g → List (Fin g × Fin v)
  | .row i => (List.finRange v).map (fun y => (i,y))
  | .column y => (List.finRange g).map (fun i => (i,y))

theorem distinct (L : Stripe v g) : L.sites.Nodup := by
  cases L with
  | row i =>
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun h e => h (congrArg Prod.snd e))
  | column y =>
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp (fun h e => h (congrArg Prod.fst e))

theorem at_row (i : Fin g) (z : Fin g × Fin v) :
    z∈(row i).sites ↔ z.1=i := by
  rcases z with ⟨j,y⟩
  simp [sites,eq_comm]

theorem at_column (y : Fin v) (z : Fin g × Fin v) :
    z∈(column y).sites ↔ z.2=y := by
  rcases z with ⟨i,w⟩
  simp [sites,eq_comm]

end Stripe

abbrev ScoreTable (S : Fin j→AtomTemplate v g) := (a : Fin j) → Fin (S a).free → Fin v → Rat

def Stripe.holds (L : Stripe v g) (q : ScoreTable S) :=
  ∀ a x y,q a x y≠0→((S a).guest,y)∈L.sites

noncomputable def scoreEntry (q : ScoreTable S) (z : Fin g × Fin v) (t : AtomChoice S) :=
  ((List.finRange (S t.1).free).map fun x =>
    if (S t.1).guest=z.1 ∧ t.2.atFree x=z.2 then q t.1 x z.2 else 0).sum

noncomputable def scored (L : Stripe v g) (q : ScoreTable S) : BulkWatch S :=
  BulkWatch.indexBy (slotSite j) slotSite_injective L.sites L.distinct (scoreEntry q)

theorem scoreEntry_envelope (q : ScoreTable S) (C : Rat)
    (cap : ∀ a x y,Box (q a x y) C) (z : Fin g × Fin v) (t : AtomChoice S) :
    Box (scoreEntry q z t) (C*markedSlot (fun _ _ => true) z.1 z.2 t) := by
  rcases t with ⟨a,X⟩
  rw [←marked_sum,←rat_sum_map_scale]
  apply sum_box
  intro x _
  rw [realization_slot_word]
  by_cases i : (S a).guest=z.1 <;> by_cases y : X.atFree x=z.2 <;>
    simp only [i,y,indicator,true_and,false_and,and_true,ite_true,ite_false,
      decide_true,decide_false,Bool.false_eq_true,Rat.mul_one,Rat.mul_zero]
  · exact cap _ _ _
  all_goals exact ⟨by decide,Rat.le_refl⟩

theorem score_tariff (L : Stripe v g) (q : ScoreTable S) (C : Rat) (C0 : 0≤C)
    (cap : ∀ a x y,Box (q a x y) C) : BulkMeter S C (scored L q) := by
  let m : BulkMark S := fun _ _ => true
  let w : Fin g→Fin v→Rat := fun _ _ => C
  have b : ∀ z∈L.sites,Box (w z.1 z.2) C := fun _ _ => ⟨by unfold w;grind,Rat.le_refl⟩
  have base : BulkMeter S C (slotWatch L.sites L.distinct m w) := by
    cases L with
    | row i => exact .row _ _ _ _ b i (fun z h => (Stripe.at_row i z).mp h)
    | column y => exact .column _ _ _ _ b y (fun z h => (Stripe.at_column y z).mp h)
  apply BulkMeter.flexible (scored L q) _ base rfl
  intro u h t
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  rw [scored,slotWatch,BulkWatch.indexBy_coeff,BulkWatch.indexBy_coeff]
  exact scoreEntry_envelope q C cap z t

end BHPT.AtomPrep.PinMerge
