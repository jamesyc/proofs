module
public import BHPT.PathChestDispatch

@[expose] public section

/-! The at-most-two-root physical stock is tested per row, not per
matching of that row's old and new anchors. This includes the two sites
of one matched index, even though F's signed words exclude such pairs. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {b j q m : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (D : DBook I L G j q)

local notation "V" => Fin (hostOrder b)

def pool (i : Fin j) := (List.finRange (hostOrder b)).filter (D.free i)

structure Stock (w d u : Rat) : Prop where
  active : ∀ i a s,D.old i a s ≠ L.special
  common : ∀ i (Y : List V),Y.Nodup → Y.length≤2 → (∀ x∈Y,x≠L.special) →
    Near ((PathEnumeration.common G (pool D i) Y).length:Rat) (w*d^Y.length) u

structure Margin (w d l h u : Rat) : Prop where
  low : ∀ a : Nat, a≤2 → l*(w*d^a)+(5:Rat)+u≤w*d^a
  high : ∀ a : Nat, a≤2 → w*d^a+u≤h*(w*d^a)

theorem stock_fixed (X : Fin j→DHall.Assignment q) {w d u : Rat}
    (stock : Stock D w d u) : Stock (D.redispatch X) w d u :=
  ⟨stock.active,stock.common⟩

theorem inside_pool (k : DBook.Key j q) (i : Fin 3) :
    (D.arm k).pool (Piece.inside i) = pool D k.1.1 := by
  have h0 : (Piece.inside i).val≠0 := by change i.val+1≠0; omega
  have h1 : (Piece.inside i).val≠3+1 := by change i.val+1≠3+1; have h := i.isLt; omega
  rw [Piece.pool,dite_eq_right h0,dite_eq_right h1]
  simp only [DBook.arm,Bool.and_true,pool]

theorem active_pool {w d u : Rat} (stock : Stock D w d u)
    (k : DBook.Key j q) (i : Fin (3+2)) (x : V)
    (hx : x∈(D.arm k).pool i) : x≠L.special := by
  have n (s) : D.new k.1.1 k.1.2 s≠L.special := by
    cases s
    · exact L.left_active _
    · exact L.right_active _
  rw [Piece.pool] at hx
  split at hx
  · obtain rfl := List.mem_singleton.mp hx
    change (if k.2 then D.new k.1.1 k.1.2 true else D.old k.1.1 k.1.2 false)≠L.special
    split
    · exact n _
    · exact stock.active _ _ _
  · split at hx
    · obtain rfl := List.mem_singleton.mp hx
      change (if k.2 then D.old k.1.1 k.1.2 true else D.new k.1.1 k.1.2 false)≠L.special
      split
      · exact stock.active _ _ _
      · exact n _
    · have p : D.free k.1.1 x=true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).1
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp p).2

theorem bands_of_stock {w d l h u : Rat}
    (stock : Stock D w d u) (margin : Margin w d l h u)
    (w0 : 0<w) (d0 : 0<d) (l0 : 0<l) (h0 : 0<h) : Bands D w d l h := by
  intro a
  refine ⟨w0,d0,l0,h0,?_⟩
  intro i Y hy hl hc
  let k := (DBook.keys j q).get a
  have active (x) (hx : x∈Y) : x≠L.special := by
    obtain ⟨v,hv⟩ := hc x hx
    exact active_pool D stock k v x hv
  obtain ⟨up,down⟩ := stock.common k.1.1 Y hy hl active
  have low := margin.low _ hl
  have high := margin.high _ hl
  unfold jobs
  rw [inside_pool]
  change l*(w*d^Y.length)+(5:Rat)≤((common G (pool D k.1.1) Y).length:Rat) ∧ _
  exact ⟨by grind only,Rat.le_trans up high⟩

end BHPT.PathCase.StageG.Arm
