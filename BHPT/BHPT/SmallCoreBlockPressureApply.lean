module
public import BHPT.SmallCoreBlockPressure

@[expose] public section

namespace BHPT.SmallCore.BlockEligibility
open SafePairs PaperPressure

namespace State
variable {F : Family b} (S : State F)

/-- Every exclusion names the same actual structure used in the
proof; budget arithmetic spends less than the required mask margin. -/
theorem paper_side_offer (i : Fin b) (u : Fin (F i).order) (mode : Mode b)
    (base extra : List (Fin b)) (nd : base.Nodup)
    (R T q : Nat) (large : 1000000≤R) (micro : 1000*R^100*T≤q)
    (guest : ∀ j,(S.occupied j).length≤T)
    (resident : ∀ x,(S.usersOf x).length≤K R*T)
    (owners : ∀ O,mode=.owners O→(∀ j,(ownedBy O j).length≤2000) ∧
      ∀ x,(O x).length≤8)
    (order : (S.predecessorNames i u).length≤2001+2*R^2)
    (degree : ∀ y,S.used.degree y≤K R*T) :
    base.length≤(S.offered i u mode base extra).length+q/(1000*R^40)+extra.length := by
  have protect : (S.protectionBans i mode).length≤K R*T+16000*T := by
    cases mode with
    | directed =>
      exact Nat.le_trans (resident i) (Nat.le_add_right _ _)
    | owners O =>
      have bounds := owners O rfl
      exact Nat.le_trans (S.owners_ban_length i O T 2000 8 guest (bounds.1 i) bounds.2) (by omega)
  have h := S.side_budget i u mode base extra nd T extra.length (K R*T+16000*T)
    (2001+2*R^2) (K R*T) (guest i) protect order
    (fun y _ => Nat.le_trans (S.used_neighbors_degree_bound y) (degree y)) (Nat.le_refl _)
  have eq : T+(K R*T+16000*T)+(K R*T)*(2001+2*R^2)=PaperPressure.side R T := by
    unfold PaperPressure.side
    rw [Nat.mul_comm (K R*T)]
    omega
  have byParts : base.length≤(S.offered i u mode base extra).length+
      (T+(K R*T+16000*T)+(K R*T)*(2001+2*R^2))+extra.length := by omega
  rw [eq] at byParts
  exact Nat.le_trans byParts (Nat.add_le_add_right (Nat.add_le_add_left (side_scale R T q large micro) _) _)

end State

namespace Charge
variable {F : Family b}

/-- The actual final predecessor ledger controls the weighted amount
of sites whose own earlier blocked set contains a fixed host. -/
theorem paper_fixed_host (L : List (Charge F)) (N : State F) (mode : Mode b) (x : Fin b)
    (monotone : ∀ c∈L,c.before.Extends N)
    (R T q : Nat) (large : 1000000≤R) (micro : 1000*R^100*T≤q)
    (t : Rat) (t0 : 0≤t)
    (guestMass : ∀ i,rowMass L (fun s => s.guestFee i)≤2*t)
    (predecessorMass : ∀ y,rowMass L (fun s => s.predecessorFee y)≤(K R:Rat)*t)
    (guest : ∀ j,(N.occupied j).length≤T)
    (resident : (N.usersOf x).length≤K R*T)
    (owners : ∀ O,mode=.owners O→(∀ j,(ownedBy O j).length≤2000) ∧
      ∀ a,(O a).length≤8)
    (degree : N.used.degree x≤K R*T) :
    rowMass L (fun s => s.missedFee mode x)≤(q:Rat)*t/(1000*(R:Rat)^40) := by
  let D := K R*T
  have shield : (N.shieldTargets x mode).length≤16000*D+T := by
    cases mode with
    | directed => exact Nat.le_trans (guest x) (Nat.le_add_left _ _)
    | owners O =>
      have ow := owners O rfl
      have h := N.owners_targets_bound x O D 2000 8 resident ow.1 ow.2
      exact Nat.le_trans h (Nat.le_add_right _ _)
  have cap := fixed_host_budget L N mode x monotone (2*t) ((K R:Rat)*t)
    (Rat.mul_nonneg (by decide) t0) (Rat.mul_nonneg Rat.natCast_nonneg t0) guestMass predecessorMass
    D (16000*D+T) D resident shield (Nat.le_trans (N.used_neighbors_degree_bound x) degree)
  have h : (D:Rat)*(2*t)+((16000*D+T:Nat):Rat)*(2*t)+(D:Rat)*((K R:Rat)*t)≤(dual R T:Rat)*t := by
    unfold dual
    dsimp only [D]
    push_cast
    grind
  exact Rat.le_trans (Rat.le_trans cap h) (weighted_dual_scale R T q large micro t t0)

end Charge
end BHPT.SmallCore.BlockEligibility
