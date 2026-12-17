module
public import BHPT.PathChestSlotRates

@[expose] public section

/-! Calibrate the old graph at density c, not the future graph at d.
Only the scalar transfers for the three possible support sizes
(0, 1, 2) and the endpoint demand remain after these tests. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)

variable {j : Nat} {S : Fin j→AtomTemplate (hostOrder b) m}
  {z : BulkSite (hostOrder b) m j → Rat} {d Δ w l h c a α β : Rat} {q : GuestScale}

structure OldCount (c w a : Rat) : Prop where
  pools : ∀ i s (Y : List (Fin (hostOrder b))),Y.Nodup → Y.length≤2 →
    (∀ y∈Y,rootScope E i y) →
    Near ((PathMenu.eligible G (k:=0)
      (fun _ => roleGate E.free E.side (E.origin i).1 s) 0 Y).length:Rat)
      (w*c^Y.length) a
  hits : ∀ s,jobsAt E s≠[] → ∀ x,E.free s x=true →
    Near (guestHits E s x) (2*c*((jobsAt E s).length:Rat)) a

structure RateMargins (v : Nat) (c d w l h a α β Δ : Rat) (q : GuestScale) : Prop where
  w0 : 0<w
  d0 : 0<d
  l0 : 0<l
  h0 : 0<h
  short : ∀ k : Nat,k≤2 →
    l*(w*d^k)+8+Δ*(v:Rat) ≤ (w*c^k-a)*α^k ∧
    (w*c^k+a)*β^k+Δ*(v:Rat) ≤ h*(w*d^k)
  guest : ∀ n : Nat, Near (n:Rat) q.jobs q.jobErr →
    2*d*n-(q.hitErr-Δ*v)≤(2*c*n-a)*α ∧
    (2*c*n+a)*β≤2*d*n+(q.hitErr-Δ*v)

private theorem pow_r_nonneg {x : Rat} (p : 0≤x) (k : Nat) : 0≤x^k := by
  induction k with
  | zero => rw [Rat.pow_zero]; decide
  | succ _ ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih p

theorem price_old (S : Fin j→AtomTemplate (hostOrder b) m)
    (counts : FrozenMasks E q) (old : OldCount E c w a)
    (band : RateBand G z α β) (bounds : RateMargins (hostOrder b) c d w l h a α β Δ q) :
    PoolScores E G S z w d l h Δ ∧ AnchorScores E S z d Δ q := by
  constructor
  · refine ⟨bounds.w0,bounds.d0,bounds.l0,bounds.h0,?_⟩
    intro i s Y nd le scope
    have oldY := old.pools i s Y nd le scope
    have p := menu_rates S band (roleGate E.free E.side (E.origin i).1 s) Y
    have u := Rat.mul_le_mul_of_nonneg_right oldY.up (pow_r_nonneg band.high Y.length)
    have r := Rat.mul_le_mul_of_nonneg_right oldY.down (pow_r_nonneg band.low Y.length)
    have price := bounds.short _ le
    dsimp only
    grind only
  · intro s ne x free
    have oldX := old.hits s ne x free
    have p := menu_rates S band (anchorGate E s) [x]
    rw [←guest_hit_menu E s x free] at p
    simp only [List.length_cons,List.length_nil] at p
    have u := Rat.mul_le_mul_of_nonneg_right oldX.up band.high
    have r := Rat.mul_le_mul_of_nonneg_right oldX.down band.low
    have price := bounds.guest _ (counts.jobs s ne)
    constructor <;> grind only

end BHPT.PathCase.StageG
