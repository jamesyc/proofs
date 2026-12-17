module
public import BHPT.SmallCoreExceptionalHeavyPairs

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

variable {α : Type} [DecidableEq α] {g : Nat}
variable (B : HeavyPairBook g α)

def guestAt (x : α) : List (Fin g) :=
  (List.finRange g).filter (fun i => decide (x∈B.atGuest i))

theorem mem_guestAt (x : α) (i : Fin g) :
    i∈guestAt B x↔x∈B.atGuest i := by simp [guestAt]

/-- Translate the actual original heavy weights at every occupied
site into absolute count bounds at guest and host labels. Fractions
and asymptotic notation are omitted, so the cutoff audit can see
the floor losses explicitly. -/
theorem weighted_counts (W : Fin g→α→Nat) (threshold rowBudget hostBudget : Nat)
    (pos : 0<threshold)
    (heavy : ∀ i x,x∈B.atGuest i→threshold≤W i x)
    (rowCap : ∀ i,mass (B.atGuest i) (W i)≤rowBudget)
    (hostCap : ∀ x,mass (guestAt B x) (fun i => W i x)≤hostBudget) :
    (∀ i,(B.atGuest i).length≤rowBudget/threshold) ∧
    (∀ x,(guestAt B x).length≤hostBudget/threshold) := by
  constructor
  · intro i
    have h := DegreeLedger.sum_map_le (B.atGuest i) (fun _ => threshold) (W i) (heavy i)
    change mass (B.atGuest i) _≤mass (B.atGuest i) _ at h
    rw [mass_const,Nat.mul_comm] at h
    exact (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans h (rowCap i))
  · intro x
    have h := DegreeLedger.sum_map_le (guestAt B x) (fun _ => threshold)
      (fun i => W i x) (fun i im => heavy i x ((mem_guestAt B x i).mp im))
    change mass (guestAt B x) _≤mass (guestAt B x) _ at h
    rw [mass_const,Nat.mul_comm] at h
    exact (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans h (hostCap x))

/-- Any previous reason involving injection at x or an already used
heavy pair incident to x is charged to the final occupancy book. The
list may overcount a guest; this only makes the upper bound safer. -/
def pairBlockedGuests (x : α) :=
  guestAt B x++(B.partners x).flatMap (guestAt B)

theorem injection_off {i : Fin g} {x : α} (h : x∈B.atGuest i) : i∈pairBlockedGuests B x :=
  List.mem_append_left _ ((mem_guestAt B x i).mpr h)

theorem prior_pair_off {i : Fin g} {x y : α}
    (a : y∈B.atGuest i) (q : y∈B.partners x) : i∈pairBlockedGuests B x :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,q,(mem_guestAt B y i).mpr a⟩)

theorem blocked_count (rowColumn hostColumn : Nat)
    (row : ∀ i,(B.atGuest i).length≤rowColumn)
    (col : ∀ x,(guestAt B x).length≤hostColumn) (x : α) :
    (pairBlockedGuests B x).length≤hostColumn+(hostColumn*rowColumn)*hostColumn := by
  have n := B.partner_count rowColumn hostColumn row col x
  have h := DegreeLedger.sum_map_le (B.partners x) (fun y => (guestAt B y).length)
    (fun _ => hostColumn) (fun y _ => col y)
  change mass (B.partners x) _≤mass (B.partners x) _ at h
  rw [mass_const,Nat.mul_comm] at h
  have z := Nat.le_trans h (Nat.mul_le_mul_right _ n)
  rw [pairBlockedGuests,List.length_append,List.length_flatMap]
  exact Nat.add_le_add (col x) z

/-- Once a true charge was raised by a pair or injection obstruction,
it's charged to that original guest in the terminal occupancy book.
A full guest's weight is charged once even when many of its moves
were blocked at the same address. -/
theorem blocked_mass (x : α) (tasks : List τ) (owner : τ→Fin g) (cost : τ→Nat)
    (rowColumn hostColumn maxGuest : Nat)
    (row : ∀ i,(B.atGuest i).length≤rowColumn)
    (col : ∀ x,(guestAt B x).length≤hostColumn)
    (known : ∀ t∈tasks,owner t∈pairBlockedGuests B x)
    (bound : ∀ i,mass tasks (fun t => if owner t=i then cost t else 0)≤maxGuest) :
    mass tasks cost≤(hostColumn+(hostColumn*rowColumn)*hostColumn)*maxGuest := by
  let G := (List.finRange g).filter (fun i => decide (i∈pairBlockedGuests B x))
  have Gn : G.Nodup := (List.nodup_finRange _).filter _
  have subset : G⊆pairBlockedGuests B x := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have members : ∀ t∈tasks,owner t∈G :=
    fun t h => List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (known t h)⟩
  have split (t : τ) (h : t∈tasks) :
      cost t=mass G (fun i => if owner t=i then cost t else 0) := by
    have sub : (G.filter (fun i => decide (owner t=i))).Perm [owner t] := by
      apply (List.perm_ext_iff_of_nodup (Gn.filter _) (by simp : ([owner t] : List (Fin g)).Nodup)).mpr
      intro i
      simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
      exact ⟨fun h => h.2.symm,fun e => ⟨e.symm ▸ members t h,e.symm⟩⟩
    have massZ := (sub.map (fun _ => cost t)).sum_nat
    rw [DegreeLedger.sum_filter_as_weight] at massZ
    simpa [mass] using massZ.symm
  have sum : mass tasks cost=mass tasks (fun t => mass G (fun i => if owner t=i then cost t else 0)) :=
    congrArg List.sum (List.map_congr_left split)
  rw [sum,mass_exchange]
  have h := DegreeLedger.sum_map_le G _ (fun _ => maxGuest) (fun i _ => bound i)
  change mass G _≤mass G _ at h
  rw [mass_const,Nat.mul_comm] at h
  have n := Nat.le_trans (Gn.length_le_of_subset subset) (blocked_count B rowColumn hostColumn row col x)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ n)

end BHPT.SmallCore.ExceptionalSelected
