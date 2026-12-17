module
public import BHPT.AtomDecompOpoint

@[expose] public section

/-! Closeness losses as actual sums over the chosen hosts. The
fixed-column estimate is deterministic conditional on the measured
source capture. The fixed-row estimate needs only ball widths.
Neither estimate treats post-exposure flags as independent. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Decomp
variable {g K w N v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat} (R : D.Expansion)

noncomputable def seen (i) (u : Face) (p : List Hop) (f : Fin D.jobs.length→Nat)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool) (y : Fin v) : Nat :=
  (((D i).anchors.filter (fun z => near (label z) y)).map (R.due i u p f)).sum

theorem seen_total (b : D.Costed w N L) (i u p f)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool)
    (lim : Nat) (width : ∀ x, ((List.finRange v).filter (near x)).length≤lim) :
    ((List.finRange v).map (R.seen i u p f label near)).sum ≤
      lim*(2^p.length*((D.atGuest i).map f).sum) := by
  unfold seen
  simp only [Tariff.filter]
  rw [Tariff.swap]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (R.due_total b i u p f))
  rw [←Tariff.scalar]
  apply DegreeLedger.sum_map_le
  intro z _
  rw [Tariff.scaled_filter _ (near (label z)),Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (width _)

def lost (i) (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool)
    (y : Fin v) (a : Fin D.jobs.length) : Prop :=
  (∃ p∈R.port i .secondary a, near (label p) y=true) ∨
  (∃ p∈R.port i .primary a,∃ r∈(D i).direct p,near (label r) y=true)

open Classical in
noncomputable def lostWeight (i) (f : Fin D.jobs.length→Nat) (label : Fin (F i).order→Fin v)
    (near : Fin v→Fin v→Bool) (y : Fin v) :=
  ((D.atGuest i).map fun a => if R.lost i label near y a then f a else 0).sum

theorem paid_loss (b : D.Costed w N L) (i f)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool) (y : Fin v) :
    R.lostWeight i f label near y ≤
      R.seen i .secondary [] f label near y + R.seen i .primary [.direct] f label near y := by
  classical
  let m := fun a => ∃ p∈R.port i .secondary a, near (label p) y=true
  let n := fun a => ∃ p∈R.port i .primary a,∃ r∈(D i).direct p,near (label r) y=true
  have q : ((D.atGuest i).map fun a => @ite Nat (m a) (Classical.propDecidable _) (f a) 0).sum ≤
      R.seen i .secondary [] f label near y := by
    apply R.loss_to_due b i .secondary [] f label (fun z => near z y) m
    intro a _ h
    rw [R.roster_here]
    exact h
  have t : ((D.atGuest i).map fun a => @ite Nat (n a) (Classical.propDecidable _) (f a) 0).sum ≤
      R.seen i .primary [.direct] f label near y := by
    apply R.loss_to_due b i .primary [.direct] f label (fun z => near z y) n
    rintro a _ ⟨p,u,r,w,k⟩
    exact ⟨r,(R.roster_one ..).mpr ⟨p,u,w⟩,k⟩
  apply Nat.le_trans _ (Nat.add_le_add q t)
  rw [←Graph.sum_map_add]
  apply DegreeLedger.sum_map_le
  intro a _
  have e : R.lost i label near y a ↔ m a ∨ n a := Iff.rfl
  by_cases x : m a <;> by_cases z : n a <;> simp [e,x,z]

theorem row_loss (b : D.Costed w N L) (i f)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool)
    (lim : Nat) (width : ∀ x, ((List.finRange v).filter (near x)).length≤lim) :
    ((List.finRange v).map (R.lostWeight i f label near)).sum ≤
      3*(lim*((D.atGuest i).map f).sum) := by
  have h := DegreeLedger.sum_map_le (List.finRange v) (R.lostWeight i f label near)
    (fun y => R.seen i .secondary [] f label near y+R.seen i .primary [.direct] f label near y)
    (fun y _ => R.paid_loss b i f label near y)
  rw [Graph.sum_map_add] at h
  refine Nat.le_trans (Nat.le_trans h (Nat.add_le_add
    (R.seen_total b i .secondary [] f label near lim width)
    (R.seen_total b i .primary [.direct] f label near lim width))) ?_
  simp only [List.length_nil,List.length_cons,Nat.pow_zero,Nat.one_mul]
  rw [show lim*(2*((D.atGuest i).map f).sum)=2*(lim*((D.atGuest i).map f).sum) by ac_rfl]
  omega

theorem column_loss (b : D.Costed w N L) (f : Fin D.jobs.length→Nat)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool)
    (y : Fin v) :
    ((List.finRange g).map fun i => R.lostWeight i f (label i) near y).sum ≤
      ((List.finRange g).map fun i => R.seen i .secondary [] f (label i) near y).sum +
      ((List.finRange g).map fun i => R.seen i .primary [.direct] f (label i) near y).sum := by
  rw [←Graph.sum_map_add]
  exact DegreeLedger.sum_map_le _ _ _ (fun i _ => R.paid_loss b i f (label i) near y)

end BHPT.AtomPrep.AtomDecomposition.Expansion
