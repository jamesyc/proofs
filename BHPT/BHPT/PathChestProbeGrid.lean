module
public import BHPT.PathChestProbeSettled

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {t f u : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {E : EBook I G t}
  {J : FProgram (hostOrder b) f u} {δ : Role → Rat} {z Δ : Rat}


noncomputable def gridE (E : EBook I G t) (L : SideLayout b)
    (J : FProgram (hostOrder b) f u) (A : List (Fin j × Fin b))
    (M : Fin j → List (Fin (hostOrder b))) :=
  frequencyTests E.roster.templates J E.side G ++
    panels E.roster.templates L (fun _ => none) G A M

theorem gridE_bound (h : 8≤d) :
    ∀ W∈gridE E L J A M, W.Bound d := by
  intro W p
  rcases List.mem_append.mp p with h|h
  · exact frequency_bound _ _ _ _ (by omega) _ h
  · exact panels_bound (by omega) _ h

theorem gridE_size :
    (gridE E L J A M).length ≤ (f*2+hostOrder b*2)*(hostOrder b+1)^2 +
      (b*6+j*3+1)^8 := by
  rw [gridE,List.length_append]
  exact Nat.add_le_add (frequency_size ..) panels_size

theorem gridE_poly (s : 16≤hostOrder b) (f0 : f≤hostOrder b) (j0 : j≤hostOrder b) :
    (gridE E L J A M).length ≤ (hostOrder b)^17 := by
  refine Nat.le_trans gridE_size ?_
  let N := hostOrder b
  have v0 : b ≤ N := by unfold N hostOrder;omega
  have vs : 16≤N := s
  have p : 16*N ≤ N^2 := by
    rw [Nat.pow_two];exact Nat.mul_le_mul_right _ vs
  have f1 : f*2+N*2≤N^2 := by unfold N at *;omega
  have a : N+1≤N^2 := by omega
  have h : b*6+j*3+1≤N^2 := by unfold N at *;omega
  have k := Nat.mul_le_mul f1 (Nat.pow_le_pow_left a 2)
  have e := Nat.pow_le_pow_left h 8
  rw [←Nat.pow_mul,←Nat.pow_add] at k
  rw [←Nat.pow_mul] at e
  have u : N^(2+2*2)≤N^(2*8) :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have w := Nat.mul_le_mul_left (N^(2*8)) (show 2≤N by omega)
  rw [Nat.mul_two,←Nat.pow_succ] at w
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans k u) e) w

end BHPT.PathCase.StageG
