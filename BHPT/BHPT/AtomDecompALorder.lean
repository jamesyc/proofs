module
public import BHPT.AtomDecompAKsupport

@[expose] public section

/-! Verify the chronological hypothesis directly on every layer
of BulkChain.create, not from the resulting one-site marginal. -/
namespace BHPT.AtomPrep.Spur
open Coins Binary Nibble BulkPattern
variable {v n : Nat} {p : Rat} {E : EdgeLaw v} {π : Nat→Nat} {m : Flags}
    {B : TrialBounds E p} {b : Bool}

def Leaves (m : Flags) (π : Nat→Nat) (n : Nat) : Prop :=
  ∀ i,i<n→m (π i)=false

theorem Leaves.tail (o : GoesUp π (n+1)) (q : Leaves m π (n+1)) :
    Leaves (later m) (fun i => π (i+1)-1) n := by
  intro i k
  have a := o (i+1) (by omega)
  rw [later,show π (i+1)-1+1=π (i+1) by omega]
  exact q _ (by omega)

theorem layer_push (o : GoesUp π (n+1)) (q : Leaves m π (n+1))
    (T : BulkChain B b (fun i => π (i+1)-1) n) (h : Safe (later m) T.layers) :
    Safe m (BulkChain.push π o T).layers := by
  have first := o 0 (by omega)
  have x : π 0-1<T.tree.side.length := by rw [T.side_size];omega
  have e : later m (π 0-1)=false := by
    rw [later,show π 0-1+1=π 0 by omega]
    exact q 0 (by omega)
  exact Safe.push B T.tree.side[π 0-1] (π 0-1) e h

theorem layer_clean (B : TrialBounds E p) (b : Bool)
    (o : GoesUp π n) (q : Leaves m π n) :
    Safe m (BulkChain.create B b n π o).layers := by
  induction n generalizing π m with
  | zero => exact True.intro
  | succ n ih =>
    rw [BulkChain.create]
    exact layer_push o q _ (ih _ (q.tail o))

theorem whole_clean (B : TrialBounds E p) (b : Bool)
    (o : GoesUp π n) (q : Leaves m π n) :
    Safe m (BulkChain.create B b n π o).tree.steps := by
  rw [BulkChain.steps]
  exact (layer_clean B b o q).snoc _ (fun _ _ _ => rfl)

theorem conditional_clean (B : TrialBounds E p) (b : Bool)
    (o : GoesUp π n) (q : Leaves m π n) (u : Fin v) :
    Safe m ((BulkChain.create B b n π o).conditional u) :=
  (layer_clean B b o q).condition u

end BHPT.AtomPrep.Spur
