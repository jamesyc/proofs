module
public import BHPT.PathCDerivedLaunch

@[expose] public section

/-! Receipt normalization for the actual first (odd) and second
(matched-seven) sweeps; the two lists of bills stay in chronological
order. The common occurrence cap may be enlarged without changing
the host, the paid stock, or the launch observations. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge
variable {b m : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}

theorem caps_of_chronology {r a c : Nat}
    (P : List (Work.Bill (G:=S.remainder) (g:=m)))
    (bills : T.bills=S.bills++P.map (Work.Bill.lift S.remainder_sub))
    (oldHost : ∀ x,x≠L.special → column (visits (Work.entries S.bills)) x≤a)
    (newHost : ∀ x,x≠L.special → column (visits (Work.entries P)) x≤c)
    (hostBudget : a+c≤2*r)
    (oldLen : ∀ p∈S.bills,p.job.length≤11)
    (newLen : ∀ p∈P,p.job.length≤7)
    (oldGuest : ∀ i,(S.bills.filter (fun p=>p.job.guest==i)).length≤1)
    (newGuest : ∀ i,(P.filter (fun p=>p.job.guest==i)).length≤r)
    (total : S.bills.length+P.length≤2*hostOrder b) : SweepCaps T L r := by
  constructor
  · intro x away
    have eq : visits (Work.entries (P.map (Work.Bill.lift S.remainder_sub))) =
        visits (Work.entries P) := by
      simp only [visits,Work.entries,List.flatMap_map,List.map_map,Function.comp_def]
      rfl
    rw [bills,Work.entries,List.map_append,visits,List.flatMap_append]
    change column (visits (Work.entries S.bills) ++
      visits (Work.entries (P.map (Work.Bill.lift S.remainder_sub)))) x≤_
    rw [eq,column,List.countP_append]
    exact Nat.le_trans (Nat.add_le_add (oldHost _ away) (newHost _ away)) hostBudget
  · intro i
    rw [bills,Interior.guest_append,Interior.guest_lift,List.length_append]
    have old := Interior.len_guest S.bills i 10 1 (fun p hp=>by have := oldLen p hp; omega) (oldGuest i)
    have new := Interior.len_guest P i 6 r (fun p hp=>by have := newLen p hp; omega) (newGuest i)
    omega
  · intro i
    rw [bills,List.filter_append,List.filter_map,List.length_append,List.length_map]
    exact Nat.add_le_add (oldGuest i) (newGuest i)
  · rw [bills,List.length_append,List.length_map]
    exact total


open Relabel J1Census ConditionalBanks

/-- The only additional stochastic input is the actual mate read from
the very pairing in the launch deck. The matched payment is certified
to remove seven-edge requests only, so the J₁ tape is still the
physical post-odd tape. -/
theorem measured_from_real_mates {j q g n t : Nat}
    (o : Fin (hostOrder b)) (W : List (Fin (hostOrder b)))
    (len : W.length=2*b) (nd : W.Nodup) (out : o∉W) (cover : ∀ x,x≠o→x∈W)
    (J : LaunchDeck (layoutOfDraw o W len nd out cover) T j q g n t)
    (s : EScale b j q n m t)
    {A : List (Fin (hostOrder b))} {R : List (Fin (hostOrder b)→Bool)}
    {ξ z uₑ u𝒻 ctr E u₀ d₀ ξ₁ : Rat} {kₑ h l r r₁ : Nat} {isJ2 : Fin m→Bool}
    (pre : LaunchCore J s A R ξ z uₑ u𝒻 ctr kₑ isJ2)
    (caps : SweepCaps T (layoutOfDraw o W len nd out cover) r)
    (price : TransportPrices r ξ z E) (Esize : ESizeSlack s E)
    (Fsize : LongSlack b g h l u₀ d₀ s.α s.τ s.Δ s.ΔD (70*E))
    (j2Pos : 1+r<kₑ) (jobs : s.Q.jobs=(kₑ:Rat)) (eWeight : uₑ*(b:Rat)=s.w)
    (uLower : u₀≤u𝒻) (dLower : d₀≤s.initial)
    {X : List (CropAddress C)} (before : T.before=S.before++X)
    (lengths : ∀ a∈X,lengthAt a=7)
    (specialPaid : ∀ a,startAt I a=o ∨ stopAt I a=o → a∈S.before)
    (raw : ∀ x≠o,Near (endIncidence x (allLongPairs J):Rat) (2*s.long) ξ₁)
    (oldCap : ∀ x≠o,column (visits (Work.entries S.bills)) x≤r₁)
    (sample : ∀ x≠o, Near (mateScore (oddLongPairs S J.fOwner) x W)
      ((star (oddLongPairs S J.fOwner) x).length/2:Rat) z)
    (starPrice : z+(ξ₁+(r₁:Rat))/2≤s.jerr)
    (diagPrice : (b:Rat)*(z+(ξ₁+(r₁:Rat))/2)≤s.ε) :
    LaunchMeasured J s h l :=
  measure_launch_with_angles J s pre caps price Esize Fsize j2Pos jobs eWeight uLower dLower
    (launch_angles_from_mates o W len nd out cover J s before lengths specialPaid
      raw oldCap sample starPrice diagPrice)

end BHPT.PathCase.StageG.CPanel
