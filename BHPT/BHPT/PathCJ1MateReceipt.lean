module
public import BHPT.PathCJ1OddConservation

@[expose] public section

/-! The real post-odd mate sampling event supplies the last two fields
of the exact Stage C receipt. All other original A/B tests and the
literal paid sweep remain the same. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge Relabel J1Census
variable {b m j q g n t : Nat}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S T : Sweep I}
local notation "V" => Fin (hostOrder b)

theorem launch_angles_from_mates (o : V) (W : List V) (len : W.length=2*b) (nd : W.Nodup)
    (out : o∉W) (cover : ∀ x,x≠o → x∈W)
    (U : LaunchDeck (layoutOfDraw o W len nd out cover) T j q g n t)
    (s : EScale b j q n m t) {X : List (CropAddress C)} (before : T.before=S.before++X)
    (lengths : ∀ a∈X,lengthAt a=7)
    (specialPaid : ∀ a,startAt I a=o ∨ stopAt I a=o → a∈S.before)
    {z ξ : Rat} {r : Nat}
    (raw : ∀ x≠o, Near (endIncidence x (allLongPairs U):Rat) (2*s.long) ξ)
    (hostCap : ∀ x≠o, column (visits (Work.entries S.bills)) x≤r)
    (sample : ∀ x≠o, Near (mateScore (oddLongPairs S U.fOwner) x W)
      ((star (oddLongPairs S U.fOwner) x).length/2:Rat) z)
    (starPrice : z+(ξ+(r:Rat))/2 ≤ s.jerr)
    (diagPrice : (b:Rat)*(z+(ξ+(r:Rat))/2) ≤ s.ε) : LaunchAngles U s := by
  obtain ⟨hs,hd⟩ := oddLong_mate_launch o W len nd out cover U before lengths specialPaid raw hostCap sample
  exact ⟨fun a=>(hd a).grow diagPrice,fun a i k=>(hs a i k).grow starPrice⟩

end BHPT.PathCase.StageG.CPanel
