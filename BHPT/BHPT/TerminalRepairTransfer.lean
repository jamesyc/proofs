module
public import BHPT.TerminalFrozenOrigins

@[expose] public section

namespace BHPT.TerminalMoments

open Binary Coins Nibble
variable {m v g : Nat} {β : Type}

/-- True symmetric difference of incident physical edges, including
any repaired additions as well as deletions. -/
noncomputable def changedNeighbors (R S : Graph v) (y : Fin v) : List (Fin v) := by
  classical
  exact (List.finRange v).filter fun z => decide (¬(R.Adj y z↔S.Adj y z))

private theorem mask_sum_change (F : β→Rat) (p q bad : β→Bool)
    (L : List β) (C : Rat) (C0 : 0≤C) (bound : ∀ t∈L,Box (F t) C)
    (diff : ∀ t∈L,bad t=false→p t=q t) :
    Box (((L.filter p).map F).sum-((L.filter q).map F).sum) (((L.filter bad).length:Rat)*C) := by
  rw [sum_filter_as_ite L p F,sum_filter_as_ite L q F,←rat_sum_map_sub]
  have each (t : β) (ht : t∈L) :
      Box ((if p t then F t else 0)-(if q t then F t else 0)) (if bad t then C else 0) := by
    cases b : bad t
    · rw [diff t ht b]
      simp only [Bool.false_eq_true,ite_false,Rat.sub_self]
      exact ⟨by grind,Rat.le_refl⟩
    · simp only [ite_true]
      have h := bound t ht
      cases p t <;> cases q t <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      all_goals exact ⟨by have l := h.1; have r := h.2; grind,by have l := h.1; have r := h.2; grind⟩
  have a := sum_box L _ _ each
  rw [←sum_filter_as_ite,rat_sum_const] at a
  exact a

theorem tail_repair_bound (F : FrozenTerminalCoefficients m v) (P : TerminalRoster m v g)
    (R S : Graph v) (allow : Fin g×Fin v→Bool) (C : Rat) (C0 : 0≤C) (u : Fin m) (y : Fin v)
    (bound : ∀ z,Box (F.weight u y z) C) :
    Box (F.tailObs P R allow u y-F.tailObs P S allow u y) (((changedNeighbors R S y).length:Rat)*C) := by
  classical
  unfold FrozenTerminalCoefficients.tailObs tailIndex changedNeighbors
  apply mask_sum_change _ _ _ _ _ C C0 (fun z _ => bound z)
  intro z _ h
  have e : R.Adj y z↔S.Adj y z := by
    by_cases b : R.Adj y z↔S.Adj y z
    · exact b
    · simp [b] at h
  simp only [e]

/-- Per-guest parent injectivity is what avoids paying twice for
a single changed physical edge in the slot row of (I). -/
theorem slot_repair_bound (F : FrozenTerminalCoefficients m v) (P : TerminalRoster m v g)
    (R S : Graph v) (C : Rat) (C0 : 0≤C) (i : Fin g) (z : Fin v)
    (bound : ∀ u y,Box (F.weight u y z) C) :
    Box (F.slotObs P R i z-F.slotObs P S i z) (((changedNeighbors R S z).length:Rat)*C) := by
  classical
  let b (u : Fin m) := decide (P.guest u=i ∧ ¬(R.Adj z (P.image u)↔S.Adj z (P.image u)))
  unfold FrozenTerminalCoefficients.slotObs TerminalRoster.slotIndex
  have e (u : Fin m) (_ : u∈List.finRange m) (h : b u=false) :
      decide (P.guest u=i ∧ R.Adj z (P.image u))=decide (P.guest u=i ∧ S.Adj z (P.image u)) := by
    by_cases uI : P.guest u=i
    · have eq : R.Adj z (P.image u)↔S.Adj z (P.image u) := by
        by_cases h' : R.Adj z (P.image u)↔S.Adj z (P.image u)
        · exact h'
        · simp [b,uI,h'] at h
      simp only [uI,true_and,eq]
    · simp [uI]
  have w := mask_sum_change (fun u => F.weight u (P.image u) z)
    (fun u => decide (P.guest u=i ∧ R.Adj z (P.image u)))
    (fun u => decide (P.guest u=i ∧ S.Adj z (P.image u))) b (List.finRange m) C C0
    (fun u _ => bound u (P.image u)) e
  let L := (List.finRange m).filter b
  have each (u : Fin m) (hu : u∈L) : P.guest u=i ∧ ¬(R.Adj z (P.image u)↔S.Adj z (P.image u)) :=
    of_decide_eq_true (List.mem_filter.mp hu).2
  have nd : (L.map P.image).Nodup := nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
    (fun h k e => P.no_repeat e ((each _ h).1.trans (each _ k).1.symm))
  have size := List.Nodup.length_le_of_subset (l₂ := changedNeighbors R S z) nd (by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (each u hu).2⟩)
  rw [List.length_map] at size
  have cap := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) C0
  exact ⟨by have h := w.1; change -((L.length:Rat)*C) ≤ _ at h; grind,
    Rat.le_trans w.2 cap⟩

end BHPT.TerminalMoments
