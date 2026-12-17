module
public import BHPT.AtomAnchorJointRun

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open PinMerge Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)}

abbrev StepRule (D : AtomDecomposition F K) (v : Nat) (O : Fin g→List (Fin v))
    (E : List (Edge v)) (p : Rat) :=
  ∀ Q : NativeAnchorState D v O E,∀ i : Fin g,∀ h : (Q.cur.A i).1<(D i).newOrder.length,
    Q.cur.AnchorRow i h p→Prop

def Consistent (I : NativeAnchorState D v O E→Prop) (Rule : StepRule D v O E p) :
    ∀ {B : NativeAnchorState D v O E} {U : List (Fin g)},NativeAnchorRun good p B U→Prop
  | _,_,.finish B _ => I B
  | _,_,.draw B i _ h row next => I B ∧ Rule B i h row ∧
      ∀ u,∀ z : 0<row.mass u,Consistent I Rule (next u z)

theorem Consistent.final {I : NativeAnchorState D v O E→Prop} {Rule : StepRule D v O E p}
    (R : NativeAnchorRun good p A W) (c : R.Consistent I Rule) {tr : Trace v} (h : R.Reaches Z tr) :
    I Z := by
  induction R generalizing tr with
  | finish B _ =>
    cases tr with
    | nil =>
      have e : Z=B := h
      exact e.symm ▸ c
    | cons _ _ => exact False.elim h
  | draw B i U hh row next ih =>
    cases tr with
    | nil => exact False.elim h
    | cons u tl =>
      obtain ⟨q,t⟩ := h
      exact ih u q (c.2.2 u q) t

theorem produce_consistent (good : D.Sound) (I : NativeAnchorState D v O E→Prop)
    (Rule : StepRule D v O E p)
    (bank : ∀ B,I B→∀ i,∀ h : (B.cur.A i).1<(D i).newOrder.length,
      ∃ row : B.cur.AnchorRow i h p,
        Rule B i h row ∧ ∀ u,∀ z : 0<row.mass u,I (B.next good i row u z)) :
    ∀ U B,I B→B.cur.todoBalance U→∃ R : NativeAnchorRun good p B U,R.Consistent I Rule := by
  intro U
  induction U with
  | nil => exact fun B i n => ⟨.finish B (B.cur.todo_empty n),i⟩
  | cons i U ih =>
    intro B iB stock
    let h := B.cur.todo_has_next stock
    obtain ⟨row,own,next⟩ := bank B iB i h
    have N u (z : 0<row.mass u) := ih (B.next good i row u z) (next u z)
      (B.cur.todo_balance_step good i stock (row.paid u z).val)
    exact ⟨.draw B i U h row (fun u z => Classical.choose (N u z)),
      iB,own,fun u z => Classical.choose_spec (N u z)⟩

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
