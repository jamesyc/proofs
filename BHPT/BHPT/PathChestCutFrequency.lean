module
public import BHPT.PathChestCutDuties

@[expose] public section

/-! The only static F tests are counts on the original graph and
the unchanged J1 rows. In particular the signed term needs no
test on a graph selected after D. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Binary BHPT.Nibble EFlip Wire Engine

variable {b j q n m g t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b}
  {D : DBook I L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook I (D.afterGraph P) t} {J : FProgram (hostOrder b) g n}

structure FSupport (L : SideLayout b) (G : Graph (hostOrder b))
    (J : FProgram (hostOrder b) g n) (s : Fin (hostOrder b)→Bool)
    (H l : Nat) (Δ ΔD α τ : Rat) : Prop where
  floor : ∀ a c (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 → L.special∉Y →
    ((4*(hostOrder b/H):Nat):Rat)+Δ*(hostOrder b:Rat) ≤
      (((PathMenu.eligible G (k:=0) (fun _ => J.staticGate s a c 0) 0 Y).length:Rat)*
        α^Y.length-ΔD*(hostOrder b:Rat))*τ^Y.length
  common : ∀ x y, x≠y → x≠L.special → y≠L.special → g ≤ l*(goodRows J x y).length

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

include M legal h total live sl sr tr z0 hb η0 point original in
theorem native_frequency {H l r : Nat} {ΔD u α β : Rat}
    {price : BulkSite (hostOrder b) m (DBook.keys j q).length→Rat}
    (census : Census L D.pending (afterWalls D P) δ u) (u0 : 0≤u)
    (ends : ∀ i,(J.ends i).1≠L.special ∧ (J.ends i).2≠L.special)
    (longs : ∀ a i k,Near (requestsOn E.side (FStock.named L a i) k (requestsOf J):Rat) long jerr)
    (margin : forecastError b η z ε (u+u) jerr≤((4*r:Nat)-2*Δ*(hostOrder b:Rat)))
    (band : RateBand G price α β)
    (support : FSupport L G J E.side H l Δ ΔD α M.τ)
    (held : ∀ W∈frequencyTests D.roster.templates J E.side G,Read W P price ΔD) :
    FrequencyTarget J L (D.afterGraph P) D.pending E.side E.roster.templates
      (remain M.T M.w) Δ H l r := by
  refine ⟨?_,support.common,e_signed_all M legal h total live sl sr tr z0 hb η0 point original
    ends (census.short u0 hb) longs margin⟩
  intro a c Y nd len away
  let good := J.staticGate E.side a c 0
  have gate : Read (menu D.roster.templates G good Y) P price ΔD :=
    held _ (List.mem_flatMap.mpr ⟨_,mem_program J E.side a c,
      List.mem_map.mpr ⟨Y,(position_mem _).mpr ⟨nd,len⟩,rfl⟩⟩)
  have low := (menu_rates D.roster.templates band good Y).1
  have pos := Rat.le_of_lt M.τ0
  have paid := menu_after_D_lower P G good Y E.roster.templates (remain M.T M.w)
    pos gate (fun x _ y _ ne => M.physical_survival (Edge.ofDistinct y x ne))
  exact Rat.le_trans (support.floor a c Y nd len away) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (by grind only) (Rat.pow_nonneg pos)) paid)

end BHPT.PathCase.StageG
