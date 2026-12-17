module
public import BHPT.SmallCoreGreedyRealize

@[expose] public section

/-! End-to-end integer mass bounds for one chosen actual greedy
type: a masked terminal witness, exact global ledger and last move. -/
namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}

theorem final_lower_masked {S : Fin q→Nat} {P T : List (Move q)}
    (law : Legal S (P++T)) (initialMax M D target : Nat)
    (small : ∀ e∈P,e.weight≤M) (initial : ∀ x,S x≤initialMax)
    (qPos : 0<q) (below : initialMax<target)
    (total : q*(target+M)+D+weight T≤mass (List.finRange q) S+weight (P++T))
    (obstructed : ∀ x,omitted P (sees (terminalWitnesses T x))≤D) :
    ∀ x,target≤final S (P++T) x := by
  intro x
  have h := terminal_mass_bound law initialMax M small initial x
  have struck := obstructed x
  by_cases belowFinal : target≤final S (P++T) x
  · exact belowFinal
  · have a : max (final S (P++T) x) initialMax<target :=
      Nat.max_lt.mpr ⟨by omega,below⟩
    have hlt := Nat.mul_lt_mul_of_pos_left (show max (final S (P++T) x) initialMax+M<target+M by omega) qPos
    omega

theorem compensated_type_bound {S : Fin q→Nat} {P T : List (Move q)}
    (law : Legal S (P++T)) (initialMax M D floor low high : Nat)
    (qPos : 0<q) (below : initialMax<low) (initialHigh : initialMax≤high)
    (initial : ∀ x,S x≤initialMax)
    (small : ∀ e∈P++T,e.weight≤M)
    (many : ∀ e∈P++T,floor≤e.allowed.length)
    (nd : ∀ e∈P++T,e.allowed.Nodup)
    (span : q*(low+M)+D+weight T≤mass (List.finRange q) S+weight (P++T))
    (obstructed : ∀ x,omitted P (sees (terminalWitnesses T x))≤D)
    (upper : mass (List.finRange q) S+weight (P++T) <
      q*low+floor*(high+1-low-M)) :
    ∀ x,low≤final S (P++T) x ∧ final S (P++T) x≤high := by
  have lo :=
    final_lower_masked law initialMax M D low
      (fun e em => small e (List.mem_append_left _ em)) initial qPos below span obstructed
  have hi := final_upper_from_total law floor low M high
    (fun x => Nat.le_trans (initial x) initialHigh) lo many nd small upper
  exact fun x => ⟨lo x,hi x⟩

end BHPT.SmallCore.RegularGreedy
