module
public import BHPT.SmallCoreExceptionalAuxRoster

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected

variable {α : Type} [DecidableEq α]

/-- The exact heavy pair invariant. Auxiliary-only pairs may repeat,
but if either endpoint was selected, the pair belongs to exactly
one original guest. -/
structure HeavyPairBook (g : Nat) (α : Type) where
  atGuest : Fin g→List α
  selected : Fin g→List α
  siteDistinct : ∀ i,(atGuest i).Nodup
  within : ∀ i,selected i⊆atGuest i
  safe : ∀ i j,∀ x y,x≠y→x∈selected i→y∈atGuest i→
    x∈atGuest j→y∈atGuest j→i=j

namespace HeavyPairBook
variable {g : Nat} (B : HeavyPairBook g α)

def partners (x : α) : List α :=
  ((List.finRange g).filter (fun i => decide (x∈B.atGuest i))).flatMap B.atGuest

theorem mem_partners (x y : α) :
    y∈B.partners x ↔ ∃ i,x∈B.atGuest i ∧ y∈B.atGuest i := by
  simp [partners,List.mem_flatMap]

def pairBan (i : Fin g) : List α := (B.atGuest i).flatMap B.partners

theorem permitted (i : Fin g) (x : α) (ok : x∉B.pairBan i) :
    ∀ y∈B.atGuest i,∀ j,¬(x∈B.atGuest j ∧ y∈B.atGuest j) := by
  intro y hy j both
  exact ok (List.mem_flatMap.mpr ⟨y,hy,(B.mem_partners y x).mpr ⟨j,both.2,both.1⟩⟩)

def start (A : Fin g→List α) (nd : ∀ i,(A i).Nodup) : HeavyPairBook g α :=
  ⟨A,fun _ => [],nd,by simp,by simp⟩

/-- Native update after inserting one new selected label. Every new
pair incident to that label is absent from *all* earlier rows. -/
def put (i : Fin g) (x : α) (no : x∉B.atGuest i) (fresh : x∉B.pairBan i) :
    HeavyPairBook g α where
  atGuest := fun j => if j=i then x::B.atGuest j else B.atGuest j
  selected := fun j => if j=i then x::B.selected j else B.selected j
  siteDistinct := by
    intro j
    by_cases h : j=i
    · subst j; simp [no,B.siteDistinct]
    · simp [h,B.siteDistinct]
  within := by
    intro j y h
    by_cases e : j=i
    · subst j
      simpa only [ite_true] using
        (List.mem_cons.mp (show y∈x::B.selected i from by simpa only [ite_true] using h)).elim
          (fun r => List.mem_cons.mpr (.inl r))
          (fun k => List.mem_cons_of_mem _ (B.within _ k))
    · simp only [e,ite_false] at h ⊢
      exact B.within j h
  safe := by
    intro j k a b ne sa sb ta tb
    by_cases jk : j=k
    · exact jk
    · by_cases ji : j=i
      · subst j
        have ki : k≠i := fun h => jk h.symm
        simp only [ite_true,ki,ite_false] at sa sb ta tb
        rcases List.mem_cons.mp sa with aEq|aOld
        · subst a
          rcases List.mem_cons.mp sb with bEq|bOld
          · exact False.elim (ne bEq.symm)
          · exact False.elim (B.permitted i x fresh b bOld k ⟨ta,tb⟩)
        · rcases List.mem_cons.mp sb with bEq|bOld
          · subst b
            exact False.elim (B.permitted i x fresh a (B.within i aOld) k ⟨tb,ta⟩)
          · exact B.safe i k a b ne aOld bOld ta tb
      · by_cases ki : k=i
        · subst k
          simp only [ji,ite_false,ite_true] at sa sb ta tb
          rcases List.mem_cons.mp ta with ea|ha
          · subst a
            rcases List.mem_cons.mp tb with eb|hb
            · exact False.elim (ne eb.symm)
            · exact False.elim (B.permitted i x fresh b hb j ⟨B.within j sa,sb⟩)
          · rcases List.mem_cons.mp tb with eb|hb
            · subst b
              exact False.elim (B.permitted i x fresh a ha j ⟨sb,B.within j sa⟩)
            · exact B.safe j i a b ne sa sb ha hb
        · simp only [ji,ki,ite_false] at sa sb ta tb
          exact B.safe j k a b ne sa sb ta tb

theorem partner_count (rowWidth hostCount : Nat)
    (rows : ∀ i,(B.atGuest i).length≤rowWidth)
    (columns : ∀ x,((List.finRange g).filter (fun i => decide (x∈B.atGuest i))).length≤hostCount) :
    ∀ x,(B.partners x).length≤hostCount*rowWidth := by
  intro x
  let L := (List.finRange g).filter (fun i => decide (x∈B.atGuest i))
  have h := DegreeLedger.sum_map_le L (fun i => (B.atGuest i).length) (fun _ => rowWidth)
    (fun i _ => rows i)
  change mass L _≤mass L _ at h
  rw [mass_const] at h
  rw [partners,List.length_flatMap]
  exact Nat.le_trans h (by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (columns x))

/-- The heavy pair ban is quadratic in one guest's actual width and
linear in the per-host guest occupancy. Overlap is counted with
multiplicity, so the result is valid with repeated auxiliary pairs. -/
theorem pair_ban_count (rowWidth hostCount : Nat)
    (rows : ∀ i,(B.atGuest i).length≤rowWidth)
    (columns : ∀ x,((List.finRange g).filter (fun i => decide (x∈B.atGuest i))).length≤hostCount) :
    ∀ i,(B.pairBan i).length≤hostCount*(rowWidth*rowWidth) := by
  intro i
  have h := DegreeLedger.sum_map_le (B.atGuest i) (fun x => (B.partners x).length)
    (fun _ => hostCount*rowWidth) (fun x _ => B.partner_count rowWidth hostCount rows columns x)
  change mass (B.atGuest i) _≤mass (B.atGuest i) _ at h
  rw [mass_const] at h
  rw [pairBan,List.length_flatMap]
  exact Nat.le_trans h (by
    have r := Nat.mul_le_mul_right (rowWidth) (rows i)
    simpa only [Nat.mul_assoc,Nat.mul_comm (B.atGuest i).length rowWidth] using Nat.mul_le_mul_left hostCount r)

/-- Therefore the heavy contribution to the two-address ticket
overlap at x and y is bounded by one site's weight, not by the
number of heavy guests. -/
theorem one_selected_overlap (weight : Fin g→α→Nat) (w : Nat)
    (during : ∀ i x,x∈B.selected i→weight i x≤w) {x y : α} (ne : x≠y) :
    Series (fun i => if x∈B.selected i ∧ y∈B.atGuest i then weight i x else 0)≤w := by
  by_cases nz : ∃ i,x∈B.selected i ∧ y∈B.atGuest i
  · obtain ⟨i,hi⟩ := nz
    have h (j : Fin g) :
        (if x∈B.selected j ∧ y∈B.atGuest j then weight j x else 0)≤
          (if i=j then w else 0) := by
      by_cases z : x∈B.selected j ∧ y∈B.atGuest j
      · have e := B.safe i j x y ne hi.1 hi.2 (B.within j z.1) z.2
        subst j
        simp [hi,during i x hi.1]
      · simp [z]
    exact Nat.le_trans (series_le _ _ h) (Nat.le_of_eq (series_point i w))
  · have z (i : Fin g) : ¬(x∈B.selected i ∧ y∈B.atGuest i) := fun h => nz ⟨i,h⟩
    simp [z,series_const]

end HeavyPairBook
end BHPT.SmallCore.ExceptionalSelected
