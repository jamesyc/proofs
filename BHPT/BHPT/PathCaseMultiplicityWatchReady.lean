module
public import BHPT.PathCaseMultiplicityCompletion
public import BHPT.AtomBulkFinishMeter

@[expose] public section

/-! Original `BulkWatch` labels (including degree watches) share the
same ordinary staged law that supports endpoint multiplicities. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary PathCase

theorem chronological_watch_ready (K power : Nat) (P Q C η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (C1 : 1≤C) (η0 : 0<η) :
    let Br := 2*K+2
    ∃ Sched : RoundingSchedule Br 1 C Q Q η, ∃ N₀ : Nat, ∀ v≥N₀,
    ∀ {g j : Nat} (S : Fin j→AtomTemplate v g) (T : List (AtomChoice S))
      (w : Fin T.length→Rat) (L : List (BulkWatch S))
      (_nonnegative : ∀ e,0≤w e) (_stock : ∀ i,0<atomRawMass T i w)
      (_rank : ∀ i,(S i).free≤K)
      (_individual : ∀ f,normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g,(count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_bound : ∀ W∈L,W.bounded C) (_width : ∀ W∈L,(W.sites.length:Rat)≤Q*(v:Rat))
      (_many : bulkDimension T (normalizedAtomWeight T w) K L≤v^power),
    let a := normalizedAtomWeight T w
    let G := atomChoiceHypergraph T
    let H := padRank G Br
    let I := bulkRows L
    let U := bulkSites S
    let τ := bulkTest T a
    let τ' := fun i=>liftTest Br (τ i)
    let U' := fun i=>(U i).map (oldSite T.length Br)
    FractionalTests G a Br 1 C (BulkIndex S) I τ U ∧
    (∀ f∈I,((U f).length:Rat)≤Q*(v:Rat)) ∧
    ∃ A : CalibratedHistorySpec H Sched.J Br v power (fractionRows H a I τ') I τ' U' Sched.surv Sched.lam
      Sched.rowNoise (Sched.supportNoise*(v:Rat)) (2*(Sched.mixedNoise*(v:Rat))) Sched.rowNoise
      (Q*energyConstant Br C*Sched.lam*Sched.lam*(v:Rat)), A.weight=a := by
  intro Br
  have Br1 : 1≤Br := by dsimp [Br]; omega
  obtain ⟨R,H,ready⟩ := padded_uniform_history Br 1 power Br1 C Q Q P η C1 Q0 Q0 P0 η0
  refine ⟨R,H,?_⟩
  intro v big g j S T w L w0 stock ranks individual degrees pairs size bound width many
  intro a G H' I U τ τ' U'
  have rank (f : Fin T.length) : (G.support f).length≤Br := by
    have o := T[f.val].2.footprint_rank T[f.val].1
    have d := ranks T[f.val].1
    exact Nat.le_trans o (by dsimp [Br]; omega)
  have sizes (i : BulkIndex S) (hi : i∈I) :
      ((τ i).length:Rat)≤Q*(v:Rat) ∧ ((U i).length:Rat)≤Q*(v:Rat) := by
    cases i with
    | inl i =>
      simpa only [τ,U,bulkTest,bulkSites,atomVacancyTest,atomDeficitSites,List.length_map,count]
        using And.intro (size i) (size i)
    | inr W =>
      have hw := width W (bulk_row_right hi)
      simpa only [τ,U,bulkTest,bulkSites,BulkWatch.test,List.length_map] using And.intro hw hw
  have cert := bulkCertificate T w w0 stock Br Br1 C C1 degrees L bound
  exact ⟨cert,(fun i hi=>(sizes i hi).2),
    ready v big G a I τ U rank cert
      (fun f=>⟨normalized_atom_weight_nonneg T w w0 stock f,
        candidate_weight_le_of_atom_stock T w w0 stock f,individual f⟩) degrees pairs sizes many⟩

end BHPT.AtomPrep
