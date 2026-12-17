module
public import BHPT.PathChestWordMovement

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z : Rat}

/-- Precisely the two probe families drawn from E. A physical
word uses up to eight labels of distinct indices. At most one
guest event occurs, with at most seven physical factors then. -/
def Required (w : List (Literal b j)) : Prop :=
  ∃ c B, Admissible c B ∧
    (w = B.map (aimed c) ∨ ∃ s : Fin j, B.length ≤ 7 ∧ w = mixedWord s c B)

def Probed (L : SideLayout b) (G : Graph (hostOrder b)) (S : List (Fin j × Fin b))
    (M : Fin j → List (Fin (hostOrder b))) (δ : Role → Rat) (z : Rat) :=
  ∀ w, Required w →
    Near (beforeCount L G S M w) (predict (sourcePrice L G δ) w) z

def Measured (F : FStock L j) (p : Rat) (δ : Role → Rat) (z : Rat) :=
  ∀ w, Required w → Near (F.fullCount w) (predict (targetPrice p δ) w) z

theorem Required.limit {w : List (Literal b j)} (k : Required w) : w.length ≤ 8 := by
  obtain ⟨c,B,e,q⟩ := k
  rcases q with rfl|⟨_,v,rfl⟩
  · rw [List.length_map];exact e.1
  · rw [mixedWord,List.length_cons,List.length_map];omega

theorem Probed.measured (q : J.FReceipt G L S M) (s : UnitRates L G p g)
    (h : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) (hb : 0 < b) (t : Probed L G S M δ z) :
    Measured q.terminal p δ (damagedBudget g z) :=
  fun w e => move_scan q s h hb w e.limit (t w e)

/-- All requested E observations transfer to the same real F packing
with one-sided debits for their actual roots. In particular, there is
no need to prove a larger E-side allowance for the upper bound. -/
theorem Probed.measured_signed (q : J.FReceipt G L S M) (s : UnitRates L G p g)
    (h : ∀ c, 0 ≤ δ c ∧ δ c ≤ 1) (hb : 0 < b) (t : Probed L G S M δ z) :
    ∀ w, Required w →
      let e := z + w.length * room g
      (q.terminal.fullCount w : Rat) ≤ predict (targetPrice p δ) w + e ∧
        predict (targetPrice p δ) w ≤ (q.terminal.fullCount w : Rat) + e + wordDebit q w :=
  fun w hw => move_scan_signed q s h hb w (t w hw)

theorem required_cross (s : Bool) (x : Fin b) :
    Required (j:=j) [.cross x (!s)] := by
  cases s with
  | false => exact ⟨.y,[(.x,x)],by simp [Admissible],.inl rfl⟩
  | true => exact ⟨.x,[(.y,x)],by simp [Admissible],.inl rfl⟩

def twoEdges (s : Bool) (x y : Fin b) : List (Literal b j) :=
  [.side ⟨s,x,!s⟩,.side ⟨s,y,!s⟩]

theorem required_two (s : Bool) (x y : Fin b) (h : x ≠ y) :
    Required (j:=j) (twoEdges s x y) := by
  cases s with
  | false => exact ⟨.x,[(.z,x),(.z,y)],by simp [Admissible,h],.inl rfl⟩
  | true => exact ⟨.y,[(.z,x),(.z,y)],by simp [Admissible,h],.inl rfl⟩

end BHPT.PathCase.StageG
