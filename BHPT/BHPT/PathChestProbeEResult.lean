module
public import BHPT.PathChestProbeMenuPlan
public import BHPT.PathChestGateRetention
public import BHPT.PathChestSignedForecast

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine BHPT.AtomPrep BHPT.Coins BHPT.Nibble Wire

variable {b j m n d : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {A : List (Fin j × Fin b)} {M : Fin j → List (Fin (hostOrder b))}
  {S : Fin n→AtomTemplate (hostOrder b) m}
  {owner : Fin j → Option (Fin m)} {V : List (Literal b j)}

variable {t f u : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {E : EBook I G t}
  {J : FProgram (hostOrder b) f u} {δ : Role → Rat} {z Δ : Rat}


/-- On the D→E handoff the menu-size component of EForecast is
not an extra forecast to prove. A read on the same frozen gate in
D, multiplied by the E survival lower bound, supplies it. The
signed debit also transfers from D, given calibrated surviving-side
rates and a signed center bound at D. -/
theorem EForecast.from_D_gates {H l r e : Nat}
    {R : Fin e→AtomTemplate (hostOrder b) m} {G₀ : Graph (hostOrder b)}
    {Q : PaidOrdinaryAtoms R} {qD : BulkSite (hostOrder b) m e→Rat}
    {ΔD ρ ε : Rat}
    (plan : MenuPlan E.roster.templates 8 17 Δ)
    (postD : G = GraphRemainder G₀ (Q.choices.flatMap AtomChoice.edges))
    (h0 : 0≤ρ) (rate : ρ≤plan.τ)
    (held : ∀ a c (Y : List (Fin (hostOrder b))),Y.Nodup → Y.length≤2 → L.special∉Y →
      Read (menu R G₀ (J.staticGate E.side a c 0) Y) Q qD ΔD)
    (lower : ∀ a c (Y : List (Fin (hostOrder b))),Y.Nodup → Y.length≤2 → L.special∉Y →
      ((4*(hostOrder b/H):Nat):Rat)+Δ*(hostOrder b:Rat) ≤
      ((menu R G₀ (J.staticGate E.side a c 0) Y).score qD-ΔD*(hostOrder b:Rat))*ρ^Y.length)
    (common : ∀ x y, x≠y → x≠L.special → y≠L.special → f ≤ l*(goodRows J x y).length)
    (ρside : Fin (hostOrder b) → Bool → Rat)
    (rateSide : ∀ x k, 0≤ρside x k ∧ ρside x k≤1)
    (ε0 : 0≤ε)
    (sideRead : ∀ x k, Read (menu R G₀ (sideGood E.side x k) [x]) Q qD ΔD)
    (fitSide : ∀ x k y, G.Adj y x → sideGood E.side x k y=true →
      ∀ h : x≠y, Near (remain plan.T plan.w (physicalToken t (Edge.ofDistinct x y h)))
        (ρside x k) ε)
    (μ : Rat)
    (center : ∀ x, Box ((ρside x true)*sideQuote R E.side G₀ x qD true -
      (ρside x false)*sideQuote R E.side G₀ x qD false -
      (endIncidence x (L.pendingPairs A):Rat) + (signedJobs E.side x (requestsOf J):Rat)) μ)
    (margin : μ+2*((hostOrder b:Rat)*ε+ΔD*(hostOrder b:Rat))≤
      ((4*r:Nat)-2*Δ*(hostOrder b:Rat)))
    (words : PanelTarget E.roster.templates L (fun _ => none) G A M (remain plan.T plan.w)
      (plannedPrice E δ) z Δ) :
    EForecast E L J A M (remain plan.T plan.w) δ z Δ H l r := by
  have debit x := signed_debit_after_D Q G₀ E.side x (L.pendingPairs A) (requestsOf J)
    E.roster.templates (remain plan.T plan.w) (ρside x) (sideRead x)
    (fun k y adj side h => fitSide x k y (postD.symm ▸ adj) side h) (rateSide x) ε0
    (center x) margin
  rw [←postD] at debit
  refine ⟨⟨?_,common,debit⟩,words⟩
  intro a c Y nd len special
  let good := J.staticGate E.side a c 0
  have w := menu_after_D_lower Q G₀ good Y E.roster.templates (remain plan.T plan.w) h0
    (held a c Y nd len special) (fun x _ y _ h =>
      Rat.le_trans rate (plan.physical_survival (Edge.ofDistinct y x h)))
  rw [←postD] at w
  exact Rat.le_trans (lower a c Y nd len special) w

/-- The repaired choices, signed budget, physical menu and every
order-eight physical/mixed count are realized in one E sample. -/
theorem pay_gridE {H l r : Nat}
    (plan : MenuPlan E.roster.templates 8 17 Δ)
    (p : EForecast E L J A M (remain plan.T plan.w) δ z Δ H l r)
    (live : Live L G) (sl : ∀ i,E.side (L.left.toFun i)=false)
    (sr : ∀ i,E.side (L.right.toFun i)=true)
    (good : ∀ x∈plan.T,E.roster.positionLegal x)
    (s : 16≤hostOrder b) (f0 : f≤hostOrder b) (j0 : j≤hostOrder b) :
    ∃ P : PaidOrdinaryAtoms E.roster.templates,
      (∀ x∈P.choices,E.roster.positionLegal x) ∧
      Frequency J L (E.after P) A E.side H l r ∧ Probed L (E.after P) A M δ z := by
  obtain ⟨Q⟩ := plan.reading (gridE E L J A M) (gridE_bound (by decide))
    (gridE_poly s f0 j0)
  exact ⟨Q.paid,fun x hx => good x (Q.legal hx),p.result live sl sr good Q⟩

end BHPT.PathCase.StageG
