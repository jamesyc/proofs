module
public import BHPT.NibbleWholeRound

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat}

def RowsStable {G : Hypergraph v m} (S : State G) (Rows : List (TrackedRow v m))
    (s : Rat) (B j : Nat) (ε : Rat) : Prop :=
  ∀ r∈Rows,StockRowInvariant S r.1 r.2 s B j ε

/-- Finite, reusable handoff from one good calibrated state to the next.
All estimates concern the same raw law and the same witness matching. -/
structure AtRound {G : Hypergraph v m} (S : State G) (B : Nat) (s : Rat)
    (ι : Type) (Rows : List (TrackedRow v m)) (Labels : List ι)
    (T : ι→ProductTest v m) (U : ι→List (Fin v)) (N K : Nat)
    (rNoise uNoise tNoise rBias tBias : Rat) where
  mark : Fin m→Rat
  legal : ∀ e,0≤mark e ∧ mark e≤1
  dead : ∀ e,(G.support e).all S.active=false → mark e=0
  cap : ∀ x,((markedPositions S [x]).map mark).sum≤1-s
  watch : WholeRoundInput G S B s ι Rows Labels T U N K rNoise uNoise tNoise
  predict : ∀ r∈Rows, Box (expectation (roundLaw S mark s) (addresses v m)
     (survivalScore S (rowTerms S r.1 r.2))-s^(B-1)*rowStock S r.1 r.2) rBias
  drift : ∀ j∈Labels,Box (expectation (roundLaw S mark s) (addresses v m)
     (testScore S (freezeTest S (T j)))-referenceTest (freezeTest S (T j))) tBias

/-- Once the finite probability budgets have been discharged in all
states satisfying the tracked row invariant, arbitrarily many fixed
rounds yield one real matching and the final simultaneous score bound.
No independent repetition of matching is assumed. -/
theorem matching_from_calibrated_rounds {ι : Type} (G : Hypergraph v m) (J B D N K : Nat)
    (B1 : 1≤B) (N2 : 2≤N) (rank : ∀ e,(G.support e).length=B)
    (Rows : List (TrackedRow v m)) (L : List ι) (T : ι→ProductTest v m) (U : ι→List (Fin v))
    (C s rNoise uNoise tNoise rBias tBias : Rat)
    (c1 : 1≤C) (s0 : 0<s) (s1 : s≤1) (u0 : 0≤uNoise) (e0 : 0≤rNoise+rBias)
    (shape : ∀ j∈L,∀ t∈T j,t.length≤B)
    (boxed : ∀ j∈L,∀ t∈T j,∀ f∈t,f.Boxed C)
    (cover : ∀ j∈L,∀ t∈T j,∀ f∈t,f.site∈U j)
    (degree : ∀ j∈L,∀ x∈U j,count (T j) (fun t => hasSite t x)≤D)
    (ready : ∀ i<J,∀ S : State G,RowsStable S Rows s B i (rNoise+rBias) →
       Nonempty (AtRound S B s ι Rows L T U N K rNoise uNoise tNoise rBias tBias)) :
    ∃ S : State G, S.matching.Nodup ∧ ∀ j∈L,
      Box (actualTest S (T j)-referenceTest (T j))
        ((J:Rat)*(tNoise+tBias)+2*C^B*(D:Rat)*(s^J*(U j).length+(J:Rat)*uNoise)) := by
  apply matching_from_controlled_rounds G J B D L T U C s uNoise (tNoise+tBias) c1
    (Rat.le_of_lt s0) s1 u0 shape boxed cover degree
    (fun i S => RowsStable S Rows s B i (rNoise+rBias))
  · intro r _
    exact stock_row_initial G r.1 r.2 s B (rNoise+rBias)
  · intro i hi S Sgood
    obtain ⟨q⟩ := ready i hi S Sgood
    obtain ⟨ω,_,rows,test⟩ := pay_whole_round S B N K B1 N2 rank s s0 s1 q.mark q.legal q.dead q.cap
      Rows L T U rNoise uNoise tNoise rBias tBias q.watch q.predict q.drift
    refine ⟨rawRound ω,?_,test⟩
    intro r hr
    exact stock_row_next S r.1 r.2 s B i (rNoise+rBias) s0 s1 e0 (Sgood r hr) ω (rows r hr)

end BHPT.Nibble
