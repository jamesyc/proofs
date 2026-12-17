module
public import BHPT.PathChestSlotAfterD

@[expose] public section

/-! One physical D draw yields the frequency tests, both projection
pools and all future Stage E guest hits. Its E words have not yet
been chosen. Neither menu depends on their values. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

open BHPT.SmallCore

variable {j₀ n : Nat} {L : SideLayout b} {D : DBook I L G j₀ n}

theorem pay_gridD_E_census {l u : Nat} (J : FProgram (hostOrder b) l u)
    {f : Literal b j₀ → Rat} {δ : Role→Rat} {z z₀ Δ d : Rat}
    (plan : MenuPlan D.roster.templates 8 18 Δ)
    (p : DForecast D (remain plan.T plan.w) f δ z₀ z Δ)
    (v0 : 16≤hostOrder b) (j0 : j₀≤hostOrder b) (m0 : m≤2*hostOrder b) (l0 : l≤hostOrder b)
    {q : GuestScale} (F : FrozenMasks E q)
    (price : AnchorScores E D.roster.templates (remain plan.T plan.w) d Δ q) :
    ∃ P : PaidOrdinaryAtoms D.roster.templates, P.choices⊆plan.T ∧
      tracks L (D.afterGraph P) D.pending (afterWalls D P) f z₀ ∧
      Census L D.pending (afterWalls D P) δ z ∧
      (∀ W∈frequencyTests D.roster.templates J E.side G, Read W P (remain plan.T plan.w) Δ) ∧
      (∀ a s (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
        Read (menu D.roster.templates G (roleGate E.free E.side a s) Y) P
          (remain plan.T plan.w) Δ) ∧
      QuasiCells (peelBook E (D.paidEdges P)) d q := by
  let v := hostOrder b
  let R := D.roster.templates
  let O := frequencyTests R J E.side G
  let X := projectedPools R G E.free E.side
  let Y := projectedPools R G (anchorGate E) (fun _ => false)
  have bound : ∀ W∈O++X++Y,W.Bound 8 := by
    intro W h
    rcases List.mem_append.mp h with k | k
    · rcases List.mem_append.mp k with a | a
      · exact frequency_bound _ _ _ _ (by decide) _ a
      · exact projectedPools_bound _ _ _ _ _ a
    · exact projectedPools_bound _ _ _ _ _ k
  have sz : O.length≤v^6 := by
    have sq : 16*v≤v^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ v0
    have f1 : l*2+v*2≤v^2 := by dsimp [v] at *; omega
    have a : v+1≤v^2 := by dsimp [v] at *; omega
    have k := Nat.mul_le_mul f1 (Nat.pow_le_pow_left a 2)
    rw [←Nat.pow_mul,←Nat.pow_add] at k
    exact Nat.le_trans (frequency_size ..) k
  have many : (O++X++Y).length≤v^17 := by
    rw [List.length_append,List.length_append]
    have x : X.length≤v^6 := projectedPools_size _ _ _ _ v0 m0
    have y : Y.length≤v^6 := projectedPools_size _ _ _ _ v0 m0
    have a := Nat.mul_le_mul_left (v^6) (show 3≤v by dsimp [v]; omega)
    rw [←Nat.pow_succ] at a
    change v^6*3≤v^7 at a
    have c : v^7≤v^17 := Nat.pow_le_pow_right (by dsimp [v]; omega) (by decide)
    omega
  obtain ⟨P,leg,tr,rows,rd⟩ := pay_gridD_with plan p v0 j0 (by decide)
    (by decide) _ bound many
  refine ⟨P,leg,tr,rows,fun W h => rd W (List.mem_append_left _ (List.mem_append_left _ h)),?_,
    cells_after_D E P F ?_ price⟩
  · intro a s Z nd le
    exact rd _ (List.mem_append_left _ (List.mem_append_right _ (mem_projectedPools _ _ _ _ a s Z nd le)))
  · intro s x
    have h := mem_projectedPools R G (anchorGate E) (fun _ => false) s false [x] (by simp) (by simp)
    have eq : roleGate (anchorGate E) (fun _ => false) s false = anchorGate E s := by
      funext w; simp [roleGate]
    rw [eq] at h
    exact rd _ (List.mem_append_right _ h)

end BHPT.PathCase.StageG
