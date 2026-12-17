module
public import BHPT.SmallCoreExceptionalDonorOmissions

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.DonorMeters
open Assisted DiffuseOwner SiteInventory ExceptionalSpread Regular.Layout.SpreadMarch
variable {w : Nat} {T : Tree} {G : Graph w} {live : List (Fin T.order)}

theorem original_child_cap (T : Tree) (r : Fin T.order) (L : List (Fin T.order))
    (ln : L.Nodup) (u : Fin T.order) : childFee T r L u≤mass L (tipCount T) := by
  apply mass_sub ((children_nd T r [] u).filter _) ln _
  exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

/-- The exact original roster bound provides the tiny one-donor
increment bound, independently of where this guest was embedded. -/
theorem roster_incidence_small (T : Tree) (L : List (Fin T.order)) (m K : Nat)
    (budget : Nat) (per : ∀ u∈L,K≤tipCount T u)
    (size : mass L (tipCount T)≤budget*m) (tiny : 10000000000*budget≤K)
    (k0 : 0<K) :
    ∀ u,incidenceCost T L u≤m/10000000000 := by
  have low := DegreeLedger.sum_map_le L (fun _=>K) (tipCount T) per
  change mass L _≤mass L _ at low
  rw [mass_const] at low
  have h := Nat.le_trans low size
  have len : 10000000000*L.length≤m := by
    have z' : (10000000000*budget)*(10000000000*L.length)≤
        (10000000000*budget)*m := by
      by_cases b : budget=0
      · simp [b]
      · calc
          (10000000000*budget)*(10000000000*L.length)≤
            K*(10000000000*L.length) := Nat.mul_le_mul_right _ tiny
          _ = 10000000000*(K*L.length) := by ac_rfl
          _ ≤ 10000000000*(budget*m) := by
            have h' : K*L.length≤budget*m := Nat.mul_comm L.length K ▸ h
            exact Nat.mul_le_mul_left _ h'
          _ = (10000000000*budget)*m := by ac_rfl
    by_cases b : budget=0
    · have zz : K*L.length=0 := by simpa only [b,Nat.zero_mul,Nat.le_zero] using h
      have lf : L.length=0 := by
        rcases Nat.mul_eq_zero.mp zz with h|h
        · omega
        · exact h
      simp [lf]
    · exact Nat.le_of_mul_le_mul_left z' (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero b))
  exact fun u => Nat.le_trans (incidenceCost_le L u) (by omega)

theorem record_original_with_roster (B : DonorMeters w) (f : PartialEmbedding T.graph G live)
    (W : List (Fin w)) (root : Fin T.order) (selected aux spread : List (Fin T.order)) (ln : live.Nodup)
    {m p K C : Nat} (ok : B.Caps m p)
    (sND : selected.Nodup) (aND : spread.Nodup)
    (per : ∀ u∈selected++aux,K≤tipCount T u)
    (total : mass (selected++aux) (tipCount T)≤C*m) (tiny : 10000000000*C≤K)
    (k0 : 0<K) (sCap : mass selected (tipCount T)≤10009*m)
    (aCap : mass spread (tipCount T)≤101*p)
    (off : ∀ u∈live,f.image u∈W→f.image u∉B.ban m p) :
    ((originalDonors f W root selected aux spread).append B).Caps m p :=
  record_original B f W root selected aux spread ln ok
    (fun u _ _ => roster_incidence_small T _ m K C per total tiny k0 u)
    (fun u _ _ => Nat.le_trans (original_child_cap T root selected sND u) sCap)
    (fun u _ _ => Nat.le_trans (original_child_cap T root spread aND u) aCap)
    off

end BHPT.SmallCore.ExceptionalSelected.DonorMeters
