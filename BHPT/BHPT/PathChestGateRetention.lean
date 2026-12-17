module
public import BHPT.PathChestProbeFrequency

@[expose] public section

/-! Stage E's actual routing gate count can use the matching read of
the same frozen gate from Stage D. Stage E only needs a lower bound
on the survival weights of its physical edges, not independence of
the two stages or all of their outcomes. -/
namespace BHPT.PathCase.StageG
open BHPT.Coins BHPT.AtomPrep BHPT.SmallCore BHPT.Nibble Wire

variable {v g j : Nat} {S : Fin j → AtomTemplate v g}
variable {G : Graph v} {q : BulkSite v g j → Rat} {ρ : Rat}

private theorem pow_nonnegative (h : 0≤ρ) (n : Nat) : 0≤ρ^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact (by decide : (0:Rat)≤1)
  | succ k ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih h

private theorem product_lower (A : List α) (f : α→Rat)
    (h0 : 0≤ρ) (low : ∀ a∈A, ρ≤f a) :
    ρ^A.length ≤ (A.map f).prod := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have h := low a (by simp)
    have z := ih (fun x hx => low x (List.mem_cons_of_mem a hx))
    have pw := pow_nonnegative h0 A.length
    rw [List.length_cons,Rat.pow_succ,Rat.mul_comm, List.map_cons,List.prod_cons]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h pw)
      (Rat.mul_le_mul_of_nonneg_left z (Rat.le_trans h0 h))

theorem Wire.menu_score_lower (S : Fin j → AtomTemplate v g) (G : Graph v)
    (good : Fin v→Bool) (Y : List (Fin v)) (p : BulkSite v g j → Rat)
    (h0 : 0≤ρ)
    (ret : ∀ x∈PathMenu.eligible G (k:=0) (fun _ => good) 0 Y,
      ∀ y∈Y, ∀ h : y≠x, ρ≤p (physicalToken j (Edge.ofDistinct y x h))) :
    ((PathMenu.eligible G (k:=0) (fun _ => good) 0 Y).length:Rat)*ρ^Y.length ≤
      (menu S G good Y).score p := by
  let A := PathMenu.eligible G (k:=0) (fun _ => good) 0 Y
  have pt (i : Fin v) (m : i∈A) :
      ρ^Y.length ≤ ((term (rays g j Y) i).map p).prod := by
    rw [readFactors]
    unfold rays
    rw [List.map_map]
    apply product_lower Y _ h0
    intro x hx
    have a : G.Adj i x := ((PathMenu.mem_eligible G _ 0 Y i).mp m).2 x hx
    have n := Graph.adj_ne (G.adj_symm a)
    change ρ≤value p i (spoke g j x id (fun h => h))
    simpa only [value,spoke,line, id_eq, dite_eq_left n] using ret i m x hx n
  change (A.length:Rat)*ρ^Y.length ≤ (scan S (rays g j Y) A).score p
  unfold BulkVacancy.score scan
  simp only [List.map_map,Function.comp_def]
  suffices ∀ B : List (Fin v), B⊆A → (B.length:Rat)*ρ^Y.length ≤
      (B.map fun i => ((term (rays g j Y) i).map p).prod).sum by
    exact this A (fun _ m => m)
  intro B sub
  induction B with
  | nil => simp
  | cons i B ih =>
    have first := pt i (sub (by simp))
    have rest := ih (fun _ m => sub (List.mem_cons_of_mem i m))
    simp only [List.length_cons, Rat.natCast_add, Rat.natCast_ofNat, List.map_cons,List.sum_cons]
    grind only

/-- Stage D's repaired sample has a literal count for the exact
same gate in Stage E. Multiplying its lower bound by the surviving
physical-edge product gives the required E margin. -/
theorem Wire.menu_after_D_lower (P : PaidOrdinaryAtoms S) (G : Graph v)
    (good : Fin v→Bool) (Y : List (Fin v))
    {pD : BulkSite v g j→Rat} {ΔD : Rat}
    {e : Nat} (R : Fin e → AtomTemplate v g) (pE : BulkSite v g e→Rat) (h0 : 0≤ρ)
    (read : Read (menu S G good Y) P pD ΔD)
    (ret : ∀ x∈PathMenu.eligible (GraphRemainder G (P.choices.flatMap AtomChoice.edges))
      (k:=0) (fun _ => good) 0 Y,
      ∀ y∈Y, ∀ h : y≠x, ρ≤pE (physicalToken e (Edge.ofDistinct y x h))) :
    ((menu S G good Y).score pD - ΔD*(v:Rat))*ρ^Y.length ≤
        (menu R (GraphRemainder G (P.choices.flatMap AtomChoice.edges)) good Y).score pE := by
  have prod := pow_nonnegative h0 Y.length
  have lo := (read_menu P G good Y read).1
  have cut := menu_score_lower R _ good Y pE h0 ret
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by grind only) prod) cut

end BHPT.PathCase.StageG
