module
public import BHPT.AtomWeightedPositions

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble Binary
variable {v g j : Nat} {S : Fin j→AtomTemplate v g}

abbrev AtomDeficit (v g : Nat) := Sum (Fin g) (Fin v)

def atomDeficitLabels (v g : Nat) : List (AtomDeficit v g) :=
  (List.finRange g).map Sum.inl++(List.finRange v).map Sum.inr

def atomDeficitMask (S : Fin j→AtomTemplate v g) : AtomDeficit v g→Fin j→Bool
  | .inl i,a => decide ((S a).guest=i)
  | .inr x,a => decide (x∈backupFixed (S := S) a)

def atomDeficitSites (S : Fin j→AtomTemplate v g) (L : AtomDeficit v g) :
    List (Fin (AtomResourceCount j v g)) :=
  ((List.finRange j).filter (atomDeficitMask S L)).map jobToken

theorem any_deficit_label (t : AtomDeficit v g) : t∈atomDeficitLabels v g := by
  cases t with
  | inl i => exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)

theorem vacancy_row_degree (T : List (AtomChoice S)) (C : Fin j→Bool)
    (x : Fin (AtomResourceCount j v g)) :
    count (atomVacancyTest T C) (fun a => hasSite a x)≤1 := by
  let L := (List.finRange j).filter C
  unfold atomVacancyTest count
  rw [List.filter_map,List.length_map]
  let p := fun a : Fin j => hasSite [emptyAtomFactor T a] x
  change (L.filter p).length≤1
  cases hList : L.filter p with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    have an : a∈L.filter p := by rw [hList]; exact List.mem_cons_self ..
    have n0 : (a::rest).Nodup := hList ▸ ((List.nodup_finRange _).filter C).filter p
    have No : rest=[] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => by
      have bn : b∈L.filter p := hList.symm ▸ List.mem_cons_of_mem _ hb
      have E : jobToken (v := v) (g := g) a=x := by
        simpa only [p,hasSite,List.any_cons,List.any_nil,Bool.or_false,emptyAtomFactor,
          vacancyFactor,decide_eq_true_eq] using (List.mem_filter.mp an).2
      have F : jobToken (v := v) (g := g) b=x := by
        simpa only [p,hasSite,List.any_cons,List.any_nil,Bool.or_false,emptyAtomFactor,
          vacancyFactor,decide_eq_true_eq] using (List.mem_filter.mp bn).2
      exact (List.nodup_cons.mp n0).1 ((job_token_inj (E.trans F.symm)).symm ▸ hb))
    subst rest
    exact Nat.le_refl _

theorem atom_deficit_fractional_tests (T : List (AtomChoice S))
    (w : Fin T.length→Rat) (rowPositive : ∀ a,0<atomRawMass T a w)
    (B : Nat) (B1 : 1≤B) :
    FractionalTests (atomChoiceHypergraph T) (normalizedAtomWeight T w) B 1 1 (AtomDeficit v g)
      (atomDeficitLabels v g) (fun t => atomVacancyTest T (atomDeficitMask S t)) (atomDeficitSites S) where
  boxed := by
    intro t _ V hV f hf
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hV
    have e := List.mem_singleton.mp hf
    subst f
    change Box 1 1 ∧ Box 0 1 ∧ ∀ e : Fin T.length,Box 0 1
    have h₁ : Box 1 1 := by constructor <;> decide
    have h₀ : Box 0 1 := by constructor <;> decide
    exact ⟨h₁,h₀,fun _ => h₀⟩
  initial := by
    intro t ht B hB f hf
    exact atom_vacancy_prediction T w rowPositive _ B hB f hf
  shape := by
    intro t _ V hV
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hV
    exact ⟨B1,by simp⟩
  degree := fun t _ x => vacancy_row_degree T (atomDeficitMask S t) x
  covers := by
    intro t _ V hV f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hV
    have e := List.mem_singleton.mp hf
    subst f
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  nd := fun t _ => List.pairwise_map.mpr
    (((List.nodup_finRange _).filter _).imp (fun ne e => ne (job_token_inj e)))

/-- One actual matching supplies *all* guest and anchor deficit
tests at once. The remaining assumptions are the raw row masses,
physical/slot fractional capacities, pair-load bound, and literal
polynomial/linear sizes, not existence of an ordinary matching. -/
theorem choose_ordinary_atom_matching (K degreePower : Nat) (P Q η : Rat)
    (P0 : 0≤P) (Q0 : 0≤Q) (η0 : 0<η) :
    ∃ v₀ : Nat,∀ v≥v₀,∀ {g j : Nat} (S : Fin j→AtomTemplate v g)
      (T : List (AtomChoice S)) (w : Fin T.length→Rat) (_nonnegative : ∀ f,0≤w f)
      (_stock : ∀ a,0<atomRawMass T a w)
      (_rank : ∀ a,(S a).free≤K)
      (_individual : ∀ f, normalizedAtomWeight T w f≤P/(v.log2:Rat)^3)
      (_degrees : ∀ x,rowStock (initial (atomChoiceHypergraph T)) x (normalizedAtomWeight T w)≤1)
      (_pairs : ∀ x y,pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
        (normalizedAtomWeight T w) x y≤P/(v.log2:Rat)^3)
      (_size : ∀ i : AtomDeficit v g, (count (List.finRange j) (atomDeficitMask S i):Rat)≤Q*(v:Rat))
      (_many : (fractionRows (atomChoiceHypergraph T) (normalizedAtomWeight T w)
        (atomDeficitLabels v g) (fun i => atomVacancyTest T (atomDeficitMask S i))).length+
          T.length*(2*K+2)+2*(atomDeficitLabels v g).length≤v^degreePower),
      ∃ A : State (atomChoiceHypergraph T),∀ i : AtomDeficit v g,
        (count (uncoveredAtomJobs T A) (atomDeficitMask S i):Rat)≤η*(v:Rat) := by
  have b : 1≤2*K+2 := by omega
  obtain ⟨N₀,choose⟩ := uniform_bounded_rank_matching (2*K+2) 1 degreePower b 1 Q Q P η
    (by decide) Q0 Q0 P0 η0
  refine ⟨N₀,?_⟩
  intro v vv g j S T w w0 stock ranks individual degrees pairs size many
  let F := fun t => atomVacancyTest T (atomDeficitMask S t)
  have cap (f : Fin T.length) : ((atomChoiceHypergraph T).support f).length≤2*K+2 := by
    have o := T[f.val].2.footprint_rank T[f.val].1
    have d := ranks T[f.val].1
    exact Nat.le_trans o (by omega)
  have sizes (x : AtomDeficit v g) (_ : x∈atomDeficitLabels v g) :
      ((F x).length:Rat)≤Q*(v:Rat)∧((atomDeficitSites S x).length:Rat)≤Q*(v:Rat) := by
    simpa only [F,atomVacancyTest,atomDeficitSites,List.length_map,count] using
      (And.intro (size x) (size x))
  obtain ⟨A,_,tested⟩ := choose v vv (atomChoiceHypergraph T) (normalizedAtomWeight T w)
    (atomDeficitLabels v g) F (atomDeficitSites S) cap (atom_deficit_fractional_tests T w stock (2*K+2) b)
    (fun f => ⟨normalized_atom_weight_nonneg T w w0 stock f,
      candidate_weight_le_of_atom_stock T w w0 stock f,individual f⟩) degrees pairs sizes many
  exact ⟨A,fun i => actual_atom_vacancy_bound T A (atomDeficitMask S i) _ (tested i (any_deficit_label i))⟩

end BHPT.AtomPrep
