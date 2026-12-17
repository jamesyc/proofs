module
public import BHPT.PathDProbeDraw

@[expose] public section

/-! A single valid selection edge for each paired-index address,
with unnormalized error on each of the two physical projections. -/
namespace BHPT.PathCase.DPair
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments Engine

variable {j b s t : Nat}

namespace Resources

variable {E : Fin j→List (Fin b)} {q : Nat} (R : Resources E q)

structure Scored (D : Deck j b) (V : Address j b→Bool) : Prop where
  rows : ∀ Q∈D.rows, Q.Good 1 →
    Near (Q.count (across j b) V:Rat) (Q.mean (across j b) E R.mass) R.rowErr
  cols : ∀ Q∈D.cols, Q.Good 4 →
    Near (Q.count (down j b) V:Rat) (Q.mean (down j b) E R.mass) R.colErr

theorem choose (D : Deck j b) (many : R.enough D) (nd : ∀ i,(E i).Nodup)
    (len : ∀ i,(E i).length≤b) :
    ∃ (ω : Address j b → Bool) (T : Trim (sample E ω) q R.excess R.drop),
      R.Scored D T.pickBit := by
  have N0 : 0<(R.N:Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le
    (Nat.pow_pos (by decide)) R.large)
  obtain ⟨ω,⟨T⟩,h⟩ := R.draw D many nd len
  have dn (i) : (sample E ω i).Nodup := (nd i).filter _
  refine ⟨ω,T,?_,?_⟩
  · intro Q hq g
    have raw : Q.Accurate (across j b) E R.N R.mass R.ε ω :=
      h (.inl Q) ((D.left Q).mpr ⟨hq,g⟩)
    have e := Q.estimate (across j b) E N0 raw g T.pickBit
      (fun i => T.row_edits dn i (List.finRange b) (List.nodup_finRange b))
    simpa only [rowErr,Nat.one_mul] using e
  · intro Q hq g
    have raw : Q.Accurate (down j b) E R.N R.mass R.ε ω :=
      h (.inr Q) ((D.right Q).mpr ⟨hq,g⟩)
    exact Q.estimate (down j b) E N0 raw g T.pickBit
      (fun x => T.col_edits dn x (List.finRange j) (List.nodup_finRange j))

end Resources
end BHPT.PathCase.DPair
