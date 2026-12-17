module
public import BHPT.PathChestCutRetention

@[expose] public section

/-! The signed forecast at E is obtained from actual physical menu
retention and the two original guest demand counts. The signed stock
identity only pays the long-class imbalance once. -/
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
  (z0 : 0≤z) (hb : 0<b) (η0 : 0≤η)
  (point : ∀ x k y,(D.afterGraph P).Adj y x → sideGood E.side x k y=true → ∀ ne : x≠y,
    Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
      (signedFraction E x k) η)
  (original : ∀ s, Near (longDiag J E.side s:Rat) ((n:Rat)/4) ε)

def forecastError (b : Nat) (η z ε κ jerr : Rat) :=
  2*((hostOrder b:Rat)*η+(z+z))+(4*ε)*(b:Rat)⁻¹+κ+2*jerr

include M legal h total live sl sr tr z0 hb η0 point original in
theorem e_signed_active (a : Bool) (i : Fin b)
    (short : Near (endIncidence (FStock.named L a i) (L.pendingPairs D.pending):Rat)
      (((j:Rat)*q)*(b:Rat)⁻¹) κ)
    (longs : ∀ k, Near (requestsOn E.side (FStock.named L a i) k (requestsOf J):Rat) long jerr) :
    Box (sideQuote E.roster.templates E.side (D.afterGraph P) (FStock.named L a i) (remain M.T M.w) true -
      sideQuote E.roster.templates E.side (D.afterGraph P) (FStock.named L a i) (remain M.T M.w) false -
      (endIncidence (FStock.named L a i) (L.pendingPairs D.pending):Rat) +
      (signedJobs E.side (FStock.named L a i) (requestsOf J):Rat))
      (forecastError b η z ε κ jerr) := by
  have plus := e_quote_named E live sl sr tr M legal a true i z0 hb η0 point
  have minus := e_quote_named E live sl sr tr M legal a false i z0 hb η0 point
  have ref := signed_degree_center (D:=D) (E:=E) (J:=J) h total original a
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul] at ref
  simp only [retainedMean,degreeMultiplier,degreeKey,ite_true,Bool.false_eq_true,ite_false,
    bankOwed,Rat.one_mul] at plus minus
  obtain ⟨pu,pd⟩ := plus
  obtain ⟨mu,md⟩ := minus
  obtain ⟨ru,rd⟩ := ref
  obtain ⟨su,sd⟩ := short
  obtain ⟨tu,td⟩ := longs true
  obtain ⟨fu,fd⟩ := longs false
  rw [signedJobs_counts,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_natCast]
  unfold forecastError
  exact ⟨by grind only,by grind only⟩

end BHPT.PathCase.StageG
