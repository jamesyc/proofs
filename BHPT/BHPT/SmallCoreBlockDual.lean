module
public import BHPT.SmallCoreBlockEligibility

@[expose] public section

/-! Dual VL §2.1 charge: for a fixed missed host, enumerate the old
guest/owner causes and the already-paid neighboring predecessor
sites. Events are charged against the one monotone final ledger. -/
namespace BHPT.SmallCore.BlockEligibility
open SafePairs MaskGram

namespace State
variable {F : Family b}

structure Extends (S N : State F) : Prop where
  occupied : ∀ i,S.occupied i⊆N.occupied i
  reserved : S.used.edges⊆N.used.edges

theorem Extends.adjacency {S N : State F} (h : S.Extends N) {x y : Fin b}
    (ed : S.used.Adj x y) : N.used.Adj x y := by
  obtain ⟨e,mem,which⟩ := ed
  exact ⟨e,h.reserved mem,which⟩

theorem Extends.users {S N : State F} (h : S.Extends N) (x : Fin b) : S.usersOf x⊆N.usersOf x := by
  intro i has
  exact (N.users_iff x i).mpr (h.occupied i ((S.users_iff x i).mp has))

variable (S : State F)

def ownerTargets (O : Fin b→List (Fin b)) (a : Fin b) : List (Fin b) :=
  (S.usersOf a).flatMap fun j => (ownedBy O j).flatMap O

def shieldTargets (a : Fin b) : Mode b→List (Fin b)
  | .directed => S.occupied a
  | .owners O => S.ownerTargets O a

theorem shield_charge {N : State F} (h : S.Extends N)
    (i a : Fin b) (mode : Mode b) (ban : a∈S.protectionBans i mode) :
    i∈N.shieldTargets a mode := by
  cases mode with
  | directed => exact h.occupied a ((S.users_iff i a).mp ban)
  | owners O =>
    obtain ⟨v,vi,mem⟩ := List.mem_flatMap.mp ban
    obtain ⟨j,jv,covered⟩ := List.mem_flatMap.mp mem
    have jOwns : j∈O v := (List.mem_filter.mp jv).1
    have user := (N.users_iff a j).mpr (h.occupied j covered)
    exact List.mem_flatMap.mpr ⟨j,user,List.mem_flatMap.mpr
      ⟨v,(owned_by_iff O j v).mpr jOwns,(owned_by_iff O i v).mp vi⟩⟩

theorem owners_targets_bound (a : Fin b) (O : Fin b→List (Fin b)) (D W K : Nat)
    (users : (S.usersOf a).length≤D)
    (active : ∀ i,(ownedBy O i).length≤W) (ownerCount : ∀ v,(O v).length≤K) :
    (S.ownerTargets O a).length≤K*W*D := by
  unfold ownerTargets
  apply Nat.le_trans (flatMap_cap _ _ (K*W) (fun j _ => ?_)) (Nat.mul_le_mul_left _ users)
  exact Nat.le_trans (flatMap_cap _ _ K (fun v _ => ownerCount v))
    (Nat.mul_le_mul_left _ (active j))

end State

structure Charge (F : Family b) where
  before : State F
  guest : Fin b
  vertex : Fin (F guest).order
  w : Rat
  nonneg : 0≤w

namespace Charge
variable {F : Family b}

def guestFee (s : Charge F) (i : Fin b) : Rat := if s.guest=i then s.w else 0

noncomputable def predecessorFee (s : Charge F) (y : Fin b) : Rat := by
  classical
  exact if y∈s.before.predecessorNames s.guest s.vertex then s.w else 0

noncomputable def missedFee (s : Charge F) (mode : Mode b) (x : Fin b) : Rat := by
  classical
  exact if x∈s.before.coreBans s.guest s.vertex mode then s.w else 0

theorem guest_fee_nonneg (s : Charge F) (i : Fin b) : 0≤s.guestFee i := by
  unfold guestFee
  split
  · exact s.nonneg
  · exact Rat.le_refl

theorem predecessor_fee_nonneg (s : Charge F) (y : Fin b) : 0≤s.predecessorFee y := by
  classical
  unfold predecessorFee
  split
  · exact s.nonneg
  · exact Rat.le_refl

private theorem row_fees_nonneg (L : List α) (c : α→Rat) (pos : ∀ i∈L,0≤c i) : 0≤rowMass L c := by
  have e := rowMass_le L (fun _ => 0) c pos
  rwa [rowMass_const,Rat.zero_mul] at e

theorem charge_one (s : Charge F) (N : State F) (monotone : s.before.Extends N)
    (mode : Mode b) (x : Fin b) :
    s.missedFee mode x≤
      rowMass (N.usersOf x) s.guestFee+rowMass (N.shieldTargets x mode) s.guestFee+
        rowMass (N.usedNeighbors x) s.predecessorFee := by
  classical
  have a0 := row_fees_nonneg (N.usersOf x) s.guestFee (fun i _ => s.guest_fee_nonneg i)
  have b0 := row_fees_nonneg (N.shieldTargets x mode) s.guestFee (fun i _ => s.guest_fee_nonneg i)
  have c0 := row_fees_nonneg (N.usedNeighbors x) s.predecessorFee (fun i _ => s.predecessor_fee_nonneg i)
  unfold missedFee
  split
  · rename_i ban
    rcases List.mem_append.mp ban with same | rest
    · have h : s.guest∈N.usersOf x := (N.users_iff x s.guest).mpr (monotone.occupied _ same)
      have payment := DiffuseOwner.test_not_too_large _ _ (fun i _ => s.guest_fee_nonneg i) _ h
      unfold guestFee at payment
      rw [ite_eq_left rfl] at payment
      change s.w≤rowMass (N.usersOf x) s.guestFee at payment
      grind
    · rcases List.mem_append.mp rest with guard | ed
      · have h := s.before.shield_charge monotone s.guest x mode guard
        have payment := DiffuseOwner.test_not_too_large _ _ (fun i _ => s.guest_fee_nonneg i) _ h
        unfold guestFee at payment
        rw [ite_eq_left rfl] at payment
        change s.w≤rowMass (N.shieldTargets x mode) s.guestFee at payment
        grind
      · obtain ⟨y,old,cause⟩ := List.mem_flatMap.mp ed
        have h := (N.used_neighbors_iff x y).mpr (N.used.adj_symm
          (monotone.adjacency ((s.before.used_neighbors_iff y x).mp cause)))
        have payment := DiffuseOwner.test_not_too_large _ _ (fun y _ => s.predecessor_fee_nonneg y) _ h
        unfold predecessorFee at payment
        rw [ite_eq_left old] at payment
        change s.w≤rowMass (N.usedNeighbors x) s.predecessorFee at payment
        grind
  · grind

theorem fixed_host_budget (L : List (Charge F)) (N : State F) (mode : Mode b) (x : Fin b)
    (monotone : ∀ c∈L,c.before.Extends N) (G W : Rat) (G0 : 0≤G) (W0 : 0≤W)
    (guestMass : ∀ i,rowMass L (fun s => s.guestFee i)≤G)
    (predMass : ∀ y,rowMass L (fun s => s.predecessorFee y)≤W)
    (D P C : Nat) (resident : (N.usersOf x).length≤D) (shield : (N.shieldTargets x mode).length≤P)
    (incident : (N.usedNeighbors x).length≤C) :
    rowMass L (fun s => s.missedFee mode x)≤(D:Rat)*G+(P:Rat)*G+(C:Rat)*W := by
  have f := rowMass_le L _ _ (fun s hs => charge_one s N (monotone s hs) mode x)
  rw [rowMass_add,rowMass_add,rowMass_swap L (N.usersOf x),rowMass_swap L (N.shieldTargets x mode),
    rowMass_swap L (N.usedNeighbors x)] at f
  have r := rowMass_le (N.usersOf x) _ (fun _ => G) (fun i _ => guestMass i)
  have p := rowMass_le (N.shieldTargets x mode) _ (fun _ => G) (fun i _ => guestMass i)
  have c := rowMass_le (N.usedNeighbors x) _ (fun _ => W) (fun i _ => predMass i)
  rw [rowMass_const] at r p c
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr resident) G0
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr shield) G0
  have e := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr incident) W0
  grind

end Charge
end BHPT.SmallCore.BlockEligibility
