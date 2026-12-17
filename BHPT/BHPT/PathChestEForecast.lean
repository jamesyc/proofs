module
public import BHPT.PathChestERetention

@[expose] public section

/-! Full native E forecast on D's original panel and census. These
are precisely the signed and unsigned hypotheses used by pay_gridE.
The mask accuracy u and panel accuracy z' may differ. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}
variable {δ : Role→Rat} {Δ η z ε κ jerr long : Rat} {side : Bool→Rat} {cross : Rat}
  (M : MenuPlan E.roster.templates 8 17 Δ)
  (legal : ∀ a∈M.T,E.roster.positionLegal a)
  (h : ∀ s,E.debit s=targetDiag D E J s)
  (total : (D.afterGraph P).edges.length=7*t+3*(j*q)+11*n)
  (live : Live L (D.afterGraph P))
  (sl : ∀ i,E.side (L.left.toFun i)=false)
  (sr : ∀ i,E.side (L.right.toFun i)=true)
  (tr : tracks L (D.afterGraph P) D.pending (afterWalls D P) (StageG.rate side cross δ) z)
  (z0 : 0≤z) (hb : 1<b) (η0 : 0≤η)
  (point : ∀ x k y,(D.afterGraph P).Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
    Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
      (signedFraction E x k) η)
  (original : ∀ s, Near (longDiag J E.side s:Rat) ((n:Rat)/4) ε)

include M legal h total live sl sr tr z0 hb η0 point original in
theorem native_forecast {H l r : Nat} {ΔD u α β z' : Rat}
    {price : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat}
    (census : Census L D.pending (afterWalls D P) δ u) (u0 : 0≤u)
    (ends : ∀ i,(J.ends i).1≠L.special ∧ (J.ends i).2≠L.special)
    (longs : ∀ a i k,Near (requestsOn E.side (FStock.named L a i) k (requestsOf J):Rat) long jerr)
    (margin : forecastError b η z ε (u+u) jerr≤((4*r:Nat)-2*Δ*(hostOrder b:Rat)))
    (band : RateBand G price α β)
    (support : FSupport L G J E.side H l Δ ΔD α M.τ)
    (held : ∀ W∈frequencyTests D.roster.templates J E.side G,Read W P price ΔD)
    (du : ∀ a,0≤δ a ∧ δ a≤1) (su : ∀ a,0≤side a ∧ side a≤1) (cu : 0≤cross ∧ cross≤1)
    (budget : (b:Rat)*(8*η)+z+8*(z+1) ≤ z'-Δ*(hostOrder b:Rat)) :
    EForecast E L J D.pending (afterWalls D P) (remain M.T M.w) δ z' Δ H l r :=
  ⟨native_frequency M legal h total live sl sr tr z0 (by omega) η0 point original census
    u0 ends longs margin band support held,
   native_panel E live sl sr tr M legal point z0 η0 hb du su cu budget⟩

end BHPT.PathCase.StageG
