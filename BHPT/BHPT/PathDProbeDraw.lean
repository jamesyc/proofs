module
public import BHPT.PathDProbeTrim

@[expose] public section

/-! One simultaneous choice and trim for an arbitrary polynomial
catalogue of genuine Stage-D tests. There is no decoupling of the two
banks, or of the horizontal and vertical catalogues. -/
namespace BHPT.PathCase.DPair
open BHPT.Coins BHPT.Nibble BHPT.TerminalMoments Engine

variable {j b s t : Nat}

def Probe.ok (Q : Probe s t) (k : Nat) : Bool :=
  decide (Q.flags.length≤k ∧ (Q.flags.map Prod.fst).Nodup)

structure Deck (j b : Nat) where
  rows : List (Probe b j)
  cols : List (Probe j b)

namespace Deck

variable (D : Deck j b) (E : Fin j→List (Fin b))

def catalogue : List (Probe b j ⊕ Probe j b) :=
  ((D.rows.filter (·.ok 1)).map Sum.inl) ++ ((D.cols.filter (·.ok 4)).map Sum.inr)

def cards (N : Nat) : Probe b j ⊕ Probe j b → List (TestTerm (Address j b)) :=
  Sum.elim (fun Q => Q.cells (across j b) E N) (fun Q => Q.cells (down j b) E N)

theorem size : D.catalogue.length≤D.rows.length+D.cols.length := by
  rw [catalogue,List.length_append,List.length_map,List.length_map]
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem left (Q : Probe b j) :
    Sum.inl Q ∈ D.catalogue ↔ Q∈D.rows ∧ Q.Good 1 := by
  simp [catalogue,Probe.ok,Probe.Good]

theorem right (Q : Probe j b) :
    Sum.inr Q ∈ D.catalogue ↔ Q∈D.cols ∧ Q.Good 4 := by
  simp [catalogue,Probe.ok,Probe.Good]

end Deck

structure Resources (E : Fin j→List (Fin b)) (q : Nat) where
  N : Nat
  K : Nat
  ε : Rat
  mass : Fin j→Rat
  excess : Nat
  drop : Nat
  positive : 0<ε
  large : rawCutoff K ε (1+(4:Rat)*1)≤N
  width : b≤N
  height : j≤N
  supply : ∀ i,0<(E i).length
  law : ∀ a,0≤rowLaw E mass a ∧ rowLaw E mass a≤1
  low : ∀ i,(q:Rat)*(N:Rat)⁻¹+ε≤mass i*(N:Rat)⁻¹
  high : ∀ i,mass i*(N:Rat)⁻¹+ε≤((q+excess:Nat):Rat)*(N:Rat)⁻¹
  money : j*excess<(q+1)*drop

namespace Resources
variable {E : Fin j→List (Fin b)} {q : Nat} (R : Resources E q)

def rowErr := (R.excess:Rat)+(R.N:Rat)*R.ε
def colErr := ((4*R.drop:Nat):Rat)+(R.N:Rat)*R.ε

def enough (D : Deck j b) := j+(D.rows.length+D.cols.length)≤R.N^R.K

theorem draw (D : Deck j b) (many : R.enough D) (nd : ∀ i,(E i).Nodup)
    (len : ∀ i,(E i).length≤b) :
    ∃ ω : Address j b → Bool,
      Nonempty (Trim (sample E ω) q R.excess R.drop) ∧
      ∀ t∈D.catalogue, -R.ε<score (Deck.cards E R.N t) ω-
        forecast (rowLaw E R.mass) (Deck.cards E R.N t) ∧
        score (Deck.cards E R.N t) ω-forecast (rowLaw E R.mass) (Deck.cards E R.N t)<R.ε := by
  have enough : j+D.catalogue.length≤R.N^R.K :=
    Nat.le_trans (Nat.add_le_add_left D.size _) many
  have raw := choose_and_trim E R.N R.K 4 1 q R.excess R.drop R.mass R.ε R.positive
    D.catalogue (Deck.cards E R.N) (by simpa using R.large) enough
    (by decide) (by decide) nd (fun i => ⟨R.supply i,Nat.le_trans (len i) R.width⟩)
    R.law R.low R.high R.money
  have L : ∀ t∈D.catalogue,(Deck.cards E R.N t).length≤1*R.N := by
    intro t _
    cases t with
    | inl Q => simpa [Deck.cards,Probe.cells] using R.width
    | inr Q => simpa [Deck.cards,Probe.cells] using R.height
  have rk : ∀ t∈D.catalogue,∀ a∈Deck.cards E R.N t,
      a.weight≤(1:Rat)/(R.N:Rat) ∧ a.bits.length≤4 := by
    intro t h
    cases t with
    | inl Q =>
      have p := ((D.left Q).mp h).2
      exact Q.degree (across j b) E R.N (k:=4) ⟨Nat.le_trans p.1 (by decide),p.2⟩
    | inr Q => exact Q.degree (down j b) E R.N ((D.right Q).mp h).2
  have sep : ∀ t∈D.catalogue,∀ a,((Deck.cards E R.N t).filter fun w => w.inspects a).length≤1 := by
    intro t _
    cases t with
    | inl Q => exact Q.sparse (across j b) E R.N
    | inr Q => exact Q.sparse (down j b) E R.N
  have distinct : ∀ t∈D.catalogue,∀ a∈Deck.cards E R.N t,(a.bits.map Prod.fst).Nodup := by
    intro t h
    cases t with
    | inl Q => exact Q.distinct (across j b) E R.N ((D.left Q).mp h).2
    | inr Q => exact Q.distinct (down j b) E R.N ((D.right Q).mp h).2
  obtain ⟨ω,_,T,h⟩ := raw L rk sep distinct
  exact ⟨ω,T,h⟩

end Resources
end BHPT.PathCase.DPair
