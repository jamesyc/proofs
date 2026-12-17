module
public import BHPT.PathChestSlotMenu

@[expose] public section

/-! Selection, quota repair and menu launch on one and the same
post-D graph. This is the physical-rate part of EForecast, not the
full signed degree or panel estimate. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary NativeSplit WeightedSplit
  Engine Wire EFlip RoleFrame

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)
  {G₀ : Graph (hostOrder b)} {j : Nat} {S : Fin j→AtomTemplate (hostOrder b) m}
  {w d l h U V fm fp : Rat}

theorem select_paid_menu
    (P : PaidOrdinaryAtoms S) {q : BulkSite (hostOrder b) m j→Rat} {ΔD : Rat}
    (post : G=GraphRemainder G₀ (P.choices.flatMap AtomChoice.edges))
    (read : ∀ a s (Y : List (Fin (hostOrder b))), Y.Nodup → Y.length≤2 →
      Read (menu S G₀ (roleGate E.free E.side a s) Y) P q ΔD)
    (sc : PoolScores E G₀ S q w d l h ΔD)
    {N K r : Nat} {ε : Rat}
    (n : 0<N) (nu : (N:Rat)≤U) (nv : (N:Rat)≤V)
    (d1 : d≤1) (hm : 123/100≤fm ∧ fm≤127/100) (hp : 123/100≤fp ∧ fp≤127/100)
    {Q : RawWindow} (pre : BeforeWords E d Q)
    (small : Q.anchors+Q.anchorErr≤U) (large : (t:Rat)≤V)
    (ε0 : 0<ε) (big : pressureCut K ε≤N) (many : 3*G.edges.length+10≤N^K)
    (debits : Bool → Int) (exactMean : ∀ s,expectedQuota E fm fp s=(debits s:Rat))
    (parity : (debits false + debits true)%2=(E.debit false + E.debit true)%2)
    (budget : ε*V+1 ≤ (r:Rat)) (supply : (r:Rat)+ε*V < (t:Rat)/10)
    {c : Nat} {D τ jobs hits Δ η : Rat} (room : SampleRoom (hostOrder b) m t c D τ Δ)
    (floor : (((hostOrder b)^6:Nat):Rat) ≤ D*(l^6*(w^6*d^7)))
    (guests : m≤2*hostOrder b) (c0 : 1≤c) (scat : scatteredEnds E c)
    (info : SlotInventory E jobs hits) (slots : slotCost w d l h jobs hits≤1-τ)
    (caps : ∀ k,(Q.price fm fp (ε*U) (ε*V) r k).upper w d l h≤1-τ)
    (width : ∀ k,(Q.price fm fp (ε*U) (ε*V) r k).width w d l h≤η) :
    ∃ J : EBook I G t, ∃ M : MenuPlan J.roster.templates 8 17 Δ,
      J.origin=E.origin ∧ J.side=E.side ∧ J.free=E.free ∧
      (∀ s,J.debit s=debits s) ∧ OriginalMenu J M ∧ M.τ=τ ∧
      (∀ x k,0≤signedFraction J x k ∧ signedFraction J x k≤1) ∧
      (∀ x k y,G.Adj y x → sideGood J.side x k y=true → ∀ ne : x≠y,
         Near (remain M.T M.w (physicalToken t (Edge.ofDistinct x y ne)))
           (signedFraction J x k) η) := by
  obtain ⟨J,o,s,f,e,p⟩ := select_fixed_pressure E P post read sc n nu nv d1 hm hp pre
    small large ε0 big many debits exactMean parity budget supply
  obtain ⟨M,orig,slack⟩ := assemble_menu J p room floor guests c0 (scattered_reuse E o scat)
    (slot_inventory_reuse E o f info) slots caps
  exact ⟨J,M,o,s,f,e,orig,slack,signedFraction_range J M (orig.legal J M),
    physical_fit_side J M orig p width⟩

end BHPT.PathCase.StageG
