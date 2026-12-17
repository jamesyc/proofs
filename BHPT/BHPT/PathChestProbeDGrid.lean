module
public import BHPT.PathChestProbeRowCensus

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {q : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {δ : Role→Rat} {z Δ : Rat}


/-- Paid D slots must be exposed jointly with physical edges.
Masks in the first family read a slot at the same tested active
index; the second family probes several slots at one tested guest. -/
noncomputable def gridD (D : DBook I L G j q) :=
  panels D.roster.templates L (guestOwner D) G D.pending (freeWalls D) ++ rowTests D

theorem gridD_bound (j0 : j≤hostOrder b) (dp : 8≤d) :
    ∀ W∈gridD D,W.Bound d := by
  intro W m
  rcases List.mem_append.mp m with p|p
  · exact panels_bound dp W p
  · exact row_restricted D j0 (by omega) W p

theorem gridD_size (D : DBook I L G j q) :
    (gridD D).length ≤ (b*6+j*3+1)^8 + (b*3+1)^4 := by
  rw [gridD,List.length_append]
  exact Nat.add_le_add panels_size (row_size _)

theorem gridD_poly (s : 16≤hostOrder b) (j0 : j≤hostOrder b) :
    (gridD D).length ≤ (hostOrder b)^17 := by
  refine Nat.le_trans (gridD_size D) ?_
  let N := hostOrder b
  have v0 : b ≤ N := by unfold N hostOrder;omega
  have vs : 16≤N := s
  have p : 16*N ≤ N^2 := by
    rw [Nat.pow_two];exact Nat.mul_le_mul_right _ vs
  have h : b*6+j*3+1≤N^2 := by unfold N at *;omega
  have k := Nat.pow_le_pow_left (show b*3+1≤N^2 by omega) 4
  have e := Nat.pow_le_pow_left h 8
  rw [←Nat.pow_mul] at k e
  have u : N^(2*4)≤N^(2*8) :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have w := Nat.mul_le_mul_left (N^(2*8)) (show 2≤N by omega)
  rw [Nat.mul_two,←Nat.pow_succ] at w
  exact Nat.le_trans (Nat.add_le_add e (Nat.le_trans k u)) w

end BHPT.PathCase.StageG
