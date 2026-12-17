module
public import BHPT.PathChestExitRunway

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {u v w d : Nat}

theorem Native.tallies (s : Native b j r g d u v w) (large : launch u v w ≤ b) :
    Tallies b j r (d+2*r) (hostOrder b) (scaleFor u v w) := by
  obtain ⟨hb,vb,_⟩ := runway large
  obtain ⟨dp,up,length,rb,limit⟩ := s.columns large
  have sq : u*u ≤ scaleFor u v w := Nat.le_max_left ..
  have ve : v ≤ scaleFor u v w := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have we : w ≤ scaleFor u v w := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have s₁ := s.slack
  have outer : hostOrder b * hostOrder b ≤ (u*u)*((d+2*r)*(d+2*r)) := by
    have u' := Nat.le_trans s₁ (Nat.mul_le_mul_left u (Nat.le_add_right d (2*r)))
    exact Nat.le_trans (Nat.mul_le_mul u' u') (Nat.le_of_eq (by ac_rfl))
  refine ⟨Nat.lt_of_lt_of_le (Nat.mul_pos up up) sq,by omega,by omega,s.subset,rb,
    ?_,?_,Nat.le_trans outer (Nat.mul_le_mul_right _ sq),?_⟩
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ we)
    have q := s.guests
    unfold hostOrder at q; omega
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ ve)
    have q := s.duties
    rw [hostOrder,Nat.mul_add,Nat.mul_one] at q
    omega
  calc
    _ ≤ 48*(u*u*((d+2*r)*(d+2*r)))*r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ outer)
    _ = (d+2*r)*(d+2*r)*(48*(u*u)*r) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ limit

theorem Native.prepared (s : Native b j r g d u v w) (large : launch u v w ≤ b)
    (rows : rowSize S r)
    (tests : Probed L G S M (slotRate b r (d+2*r) (hostOrder b))
      (tolerance b (scaleFor u v w)))
    (guest : Census L S M (slotRate b r (d+2*r) (hostOrder b))
      (tolerance b (scaleFor u v w))) :
    Prepared (scaleFor u v w) L G S M r (d+2*r) (hostOrder b) :=
  ⟨rows,s.tallies large,tests,guest⟩

end BHPT.PathCase.StageG
