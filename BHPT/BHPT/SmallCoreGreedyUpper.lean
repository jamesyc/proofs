module
public import BHPT.SmallCoreGreedyTerminal

@[expose] public section

/-! Exact upper-row control from the last actual placement. The
same move's eligibility list pays every term in the lower total. -/
namespace BHPT.SmallCore.RegularGreedy
variable {q : Nat}

theorem indicator_mass (A : List (Fin q)) (nd : A.Nodup) (v : Nat) :
    mass (List.finRange q) (fun x => if x∈A then v else 0)=v*A.length := by
  let F := (List.finRange q).filter fun x => decide (x∈A)
  have eq : F.Perm A := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) nd).mpr
    (by intro x; simp)
  have h := DegreeLedger.sum_filter_as_weight (List.finRange q) (fun x => decide (x∈A)) (fun _ => v)
  simp only [decide_eq_true_eq] at h
  change mass F (fun _ => v)=mass (List.finRange q) (fun x => if x∈A then v else 0) at h
  rw [←h,mass_const,eq.length_eq]

theorem max_total_charge {S : Fin q→Nat} {L : List (Move q)}
    (law : Legal S L) (x : Fin q) (grew : S x<final S L x)
    (floor lower M : Nat)
    (hostLower : ∀ y,lower≤final S L y)
    (many : ∀ e∈L,floor≤e.allowed.length)
    (nd : ∀ e∈L,e.allowed.Nodup) (small : ∀ e∈L,e.weight≤M) :
    q*lower+floor*(final S L x-lower-M)≤mass (List.finRange q) S+weight L := by
  obtain ⟨e,em,ex,witness⟩ := law.lastRecipient x grew
  let z := final S L x-lower-M
  have item (y : Fin q) : lower+(if y∈e.allowed then z else 0)≤final S L y := by
    by_cases h : y∈e.allowed
    · have hit := witness y h
      have cap := small e em
      have lo := hostLower y
      rw [ite_eq_left h]
      unfold z
      omega
    · simpa only [ite_eq_right h,Nat.add_zero] using hostLower y
  have sum := DegreeLedger.sum_map_le (List.finRange q)
      (fun y => lower+(if y∈e.allowed then z else 0)) (final S L) (fun y _ => item y)
  change mass (List.finRange q) _≤mass (List.finRange q) _ at sum
  rw [mass_add,mass_const,List.length_finRange,indicator_mass e.allowed (nd e em),total_final] at sum
  have fee := Nat.mul_le_mul_right z (many e em)
  rw [Nat.mul_comm lower q,Nat.mul_comm z] at sum
  change q*lower+floor*z≤_
  omega

theorem final_upper_from_total {S : Fin q→Nat} {L : List (Move q)}
    (law : Legal S L) (floor lower M cap : Nat)
    (initial : ∀ x,S x≤cap) (hostLower : ∀ y,lower≤final S L y)
    (many : ∀ e∈L,floor≤e.allowed.length)
    (nd : ∀ e∈L,e.allowed.Nodup) (small : ∀ e∈L,e.weight≤M)
    (totalSmall : mass (List.finRange q) S+weight L <
      q*lower+floor*(cap+1-lower-M)) :
    ∀ x,final S L x≤cap := by
  intro x
  have h := initial x
  by_cases large : final S L x≤cap
  · exact large
  · have budget := max_total_charge law x (by omega) floor lower M hostLower many nd small
    have sub : cap+1-lower-M≤final S L x-lower-M := by omega
    have spend := Nat.mul_le_mul_left floor sub
    omega

end BHPT.SmallCore.RegularGreedy
