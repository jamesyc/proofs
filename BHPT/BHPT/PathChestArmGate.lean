module
public import BHPT.PathChestChainSum

@[expose] public section

/-! The four edge roles and the three slot roles of a D arm,
without an independence approximation. In particular, the two
interior edge roles retain the extra, direction-specific adjacencies. -/
namespace BHPT.PathCase.StageG.Arm
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine BHPT.SmallCore

variable {v m : Nat} {G : Graph v} (C : Piece G m 3)

def Plain : Prop := ∀ i x, C.position i x=true

theorem plain_pool (plain : Plain C) (i : Fin 3) (x : Fin v) :
    x∈C.pool (Piece.inside i) ↔ C.free x=true := by
  rw [Piece.pool_inside,plain i x]
  simp

theorem gates (plain : Plain C) (x y : Fin v) :
    (Chain.edgeAllowed C 0 x y ↔ x=C.start ∧ C.free y=true) ∧
    (Chain.edgeAllowed C 1 x y ↔ C.free x=true ∧ C.free y=true ∧ G.Adj x C.start) ∧
    (Chain.edgeAllowed C 2 x y ↔ C.free x=true ∧ C.free y=true ∧ G.Adj y C.stop) ∧
    (Chain.edgeAllowed C 3 x y ↔ C.free x=true ∧ y=C.stop) := by
  have a (x) : x∈C.pool 0 ↔ x=C.start := by rw [Piece.pool_start,List.mem_singleton]
  have z (x) : x∈C.pool (Fin.last 4) ↔ x=C.stop := by rw [Piece.pool_stop,List.mem_singleton]
  have p := plain_pool C plain
  refine ⟨?_,?_,?_,?_⟩
  · change x∈C.pool 0 ∧ y∈C.pool (Piece.inside 0) ∧
      (0=1 → G.Adj x C.start) ∧ (0=2 → G.Adj y C.stop) ↔ _
    rw [a]
    simp [p]
  · change x∈C.pool (Piece.inside 0) ∧ y∈C.pool (Piece.inside 1) ∧
      (1=1 → G.Adj x C.start) ∧ (1=2 → G.Adj y C.stop) ↔ _
    simp [p]
  · change x∈C.pool (Piece.inside 1) ∧ y∈C.pool (Piece.inside 2) ∧
      (2=1 → G.Adj x C.start) ∧ (2=2 → G.Adj y C.stop) ↔ _
    simp [p]
  · change x∈C.pool (Piece.inside 2) ∧ y∈C.pool (Fin.last 4) ∧
      (3=1 → G.Adj x C.start) ∧ (3=2 → G.Adj y C.stop) ↔ _
    rw [z]
    simp [p]

theorem slots (plain : Plain C) (x : Fin v) :
    (Chain.slotAllowed C 0 x ↔ C.free x=true ∧ G.Adj x C.start) ∧
    (Chain.slotAllowed C 1 x ↔ C.free x=true) ∧
    (Chain.slotAllowed C 2 x ↔ C.free x=true ∧ G.Adj x C.stop) := by
  refine ⟨?_,?_,?_⟩ <;> simp +decide [Chain.slotAllowed,plain_pool C plain]

theorem price_bit (r : Rat) (P : Prop) [Decidable P] : (if P then r else 0)=r*tally P := by
  by_cases h : P <;> simp [h,tally]

abbrev one (w d l h : Rat) := Chain.lockPrice 0 w d l h 1 1
abbrev two (w d l h : Rat) := Chain.lockPrice 0 w d l h 2 2
abbrev bare (w d l h : Rat) := Chain.lockPrice 0 w d l h 1 0

theorem edge_quotes (plain : Plain C) (w d l h : Rat) (x y : Fin v) :
    Chain.directedQuote C w d l h 0 x y =
      one w d l h*tally (x=C.start ∧ C.free y=true) ∧
    Chain.directedQuote C w d l h 1 x y =
      two w d l h*tally (C.free x=true ∧ C.free y=true ∧ G.Adj x C.start) ∧
    Chain.directedQuote C w d l h 2 x y =
      two w d l h*tally (C.free x=true ∧ C.free y=true ∧ G.Adj y C.stop) ∧
    Chain.directedQuote C w d l h 3 x y =
      one w d l h*tally (C.free x=true ∧ y=C.stop) := by
  obtain ⟨a,b,c,e⟩ := gates C plain x y
  simp only [Chain.directedQuote,price_bit,a,b,c,e]
  exact ⟨rfl,rfl,rfl,rfl⟩

noncomputable def pin (free : Fin v→Bool) (x y a : Fin v) := tally (x=a ∧ free y=true)

noncomputable def gate (G : Graph v) (free : Fin v→Bool) (x y a : Fin v) :=
  tally (free x=true ∧ free y=true ∧ G.Adj x a)

noncomputable def armCost (G : Graph v) (free : Fin v→Bool) (w d l h : Rat)
    (x y a : Fin v) :=
  one w d l h*(pin free x y a + pin free y x a) +
  two w d l h*(gate G free x y a + gate G free y x a)

theorem arm_bill (plain : Plain C) (w d l h : Rat) (x y : Fin v) :
    ((List.finRange 4).map fun i =>
      Chain.directedQuote C w d l h i x y + Chain.directedQuote C w d l h i y x).sum =
    armCost G C.free w d l h x y C.start + armCost G C.free w d l h x y C.stop := by
  obtain ⟨a,b,c,e⟩ := edge_quotes C plain w d l h x y
  obtain ⟨f,g,p,q⟩ := edge_quotes C plain w d l h y x
  rw [show List.finRange 4=[0,1,2,3] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,
    a,b,c,e,f,g,p,q,armCost,pin,gate,and_comm,and_left_comm,and_assoc]
  grind only

theorem slot_bill (plain : Plain C) (w d l h : Rat) (x : Fin v) :
    ((List.finRange 3).map fun i => Chain.slotQuote C i x w d l h).sum =
      if C.free x then bare w d l h +
        one w d l h*(tally (G.Adj x C.start)+tally (G.Adj x C.stop)) else 0 := by
  obtain ⟨a,b,c⟩ := slots C plain x
  have first : Chain.slotRank (k:=0) 0=1 := by decide
  have mid : Chain.slotRank (k:=0) 1=0 := by decide
  have last : Chain.slotRank (k:=0) 2=1 := by decide
  rw [show List.finRange 3=[0,1,2] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero,
    Chain.slotQuote,price_bit,a,b,c,first,mid,last]
  cases C.free x <;> simp [tally,bare,one] <;> grind only

end BHPT.PathCase.StageG.Arm
