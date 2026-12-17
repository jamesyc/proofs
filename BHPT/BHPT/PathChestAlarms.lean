module
public import BHPT.PathChestColumn

@[expose] public section

/-! Aggregate release from four-name tests and the three projections
of a selected physical decomposition. No conditional matching, slot
remainder, clearance event or sequential coefficient is an input. -/
namespace BHPT.PathCase
open SmallCore
variable {b j u : Nat} {C : Chest b j} {L : List (Triangle b)}

namespace Chest

def incidence (C : Chest b j) (s : Bool) (x : Fin b) :=
  C.cross.countP fun e => (if s then e.2 else e.1) == x

theorem Physical.count_side (P : C.Physical L) (s : Bool) (x : Fin b) :
    L.countP (through s x) = C.incidence s x := by
  unfold incidence
  rw [← P.cross.countP_eq, List.countP_map]
  cases s <;> rfl

theorem eligibility_eq (C : Chest b j) (L : List (Triangle b))
    (a : Fin j × Fin b) :
    (C.eligible L a).length = (fibre L a.2).countP (fun t => C.compat t a) := by
  rw [List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  have z := (mem_fibre.mp ht).2
  simp [openSlot,compat,ready,z]

theorem row_projection (C : Chest b j) (t : Triangle b) (z : Fin b) :
    C.rowContact t z ≤ (C.jobs t.z).countP (C.compat t) := by
  unfold rowContact
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  let X := (C.jobs z).filter (fun a => C.rowMask t a.1)
  let Y := (C.jobs t.z).filter (C.compat t)
  have xn : X.Nodup := (C.pending_nodup.filter _).filter _
  have xi := col_index (C:=C) (z:=z) xn (fun _ h => (List.mem_filter.mp h).1)
  have sy : X.map Prod.fst ⊆ Y.map Prod.fst := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    have z₀ : C.rowMask t a.1 = true := (List.mem_filter.mp ha).2
    have ok : (a.1,t.z) ∈ C.pending ∧ C.openSlot [] t (a.1,t.z) :=
      of_decide_eq_true z₀
    exact List.mem_map.mpr ⟨(a.1,t.z),List.mem_filter.mpr
      ⟨mem_jobs.mpr ⟨ok.1,rfl⟩,Bool.and_eq_true_iff.mpr ⟨ok.2.2.1,ok.2.2.2.1⟩⟩,rfl⟩
  have n := xi.length_le_of_subset sy
  rw [List.length_map,List.length_map] at n
  exact n

/-- Tests for the original six stocks. The q, r and h are integer
upper bounds used in separate products. Here 4000u is a lower
rounding of the nominal single-row degree. -/
structure AlarmTests (C : Chest b j) (u : Nat) where
  guest : C.GuestTests u
  positive : 0 < u
  width : b ≤ u*u
  side : Nat
  common : Nat
  fibrePrice : Nat
  incident : ∀ s x, C.incidence s x ≤ side
  row_upper : ∀ t : Triangle b, (C.jobs t.z).countP (C.compat t) ≤ 4020*u
  four : ∀ (t : Triangle b) z, z ≠ t.x → z ≠ t.y → z ≠ t.z → C.rowContact t z ≤ common
  row_bank : side*common + 3*(4020*u) ≤ (2000*u)*(180*u)
  col_bank : (4020*u)*fibrePrice ≤ (2000*u)*(180*u)

/-- Large constant-order projection requirements on the PHYSICAL
triangle table. No particular guest assignment has been made. -/
structure Projected (A : C.AlarmTests u) (L : List (Triangle b)) : Prop where
  physical : C.Physical L
  fibre_lower : ∀ a ∈ C.pending, 3900*u ≤ (C.eligible L a).length
  fibre_upper : ∀ a ∈ C.pending, (C.eligible L a).length ≤ 4020*u
  side_upper : ∀ s g x, L.countP (C.projection s g x) ≤ A.fibrePrice

namespace Projected
variable {A : C.AlarmTests u} (P : Projected A L)
include P

theorem initial_room (z : Fin b) :
    ∃ n k, ∃ B : C.Net L z [] n k, CutRoom B.graph (2000*u) (2*(300*u)) := by
  apply A.guest.room P.physical
  intro w a ha
  obtain ⟨m,ez⟩ := mem_jobs.mp ha
  have h := P.fibre_lower a m
  rw [eligibility_eq,ez] at h
  exact h

theorem row_cost (t : Triangle b) (s : Bool) :
    mass (List.finRange b) (C.fee L (C.rowAlarm t s)) ≤ (2000*u)*(180*u) := by
  have h : L.countP (through s (t.endAt s)) ≤ A.side := by
    rw [P.physical.count_side]
    exact A.incident _ _
  exact Nat.le_trans (fee_row P.physical t s A.side A.common (4020*u)
    h (A.four t) (fun z => Nat.le_trans (row_projection C t z) (A.row_upper t))) A.row_bank

theorem col_cost (a : Fin j × Fin b) (ha : a ∈ C.pending) (s : Bool) :
    mass (List.finRange b) (C.fee L (C.colAlarm L a s)) ≤ (2000*u)*(180*u) :=
  Nat.le_trans (fee_col C L a s A.fibrePrice (4020*u) (P.side_upper s a.1)
    (P.fibre_upper a ha)) A.col_bank

theorem quota (t : Probe b j) (ht : t ∈ C.alarms L) :
    mass (List.finRange b) (C.fee L t) ≤ (2000*u)*(180*u) := by
  simp only [alarms,List.mem_append,List.mem_map] at ht
  rcases ht with (((⟨r,_,rfl⟩ | ⟨r,_,rfl⟩) | ⟨a,h,rfl⟩) | ⟨a,h,rfl⟩)
  · exact P.row_cost r false
  · exact P.row_cost r true
  · exact P.col_cost a h false
  · exact P.col_cost a h true

end Projected

end Chest
end BHPT.PathCase
