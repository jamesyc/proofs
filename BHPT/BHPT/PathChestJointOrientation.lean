module
public import BHPT.PathChestConditionalBanks

@[expose] public section

/-! Conditional Stage C index tests. Freeze the unordered pairs, then
orient each pair independently. This is not concentration of the
unordered matching around the product baseline. -/
namespace BHPT.PathCase.StageG.ConditionalBanks
open BHPT.Coins BHPT.Nibble BHPT.SmallCore BHPT.TerminalMoments Engine

variable {b : Nat} (L : SideLayout b)

abbrev PairQuery (b : Nat) := Fin (hostOrder b) → Fin (hostOrder b) → Bool

def pairTerm (Q : PairQuery b) (i : Fin b) : TestTerm (Fin b) :=
  mkTerm (Q (L.left.toFun i) (L.right.toFun i))
    (Q (L.right.toFun i) (L.left.toFun i)) i

def pairTerms (Q : PairQuery b) := (List.finRange b).map (pairTerm L Q)

def pairCount (Q : PairQuery b) (ω : Fin b → Bool) :=
  (List.finRange b).countP fun i => Q (bankSite L ω false i) (bankSite L ω true i)

def pairCenter (Q : PairQuery b) : Rat :=
  (((List.finRange b).countP fun i => Q (L.left.toFun i) (L.right.toFun i)) +
    ((List.finRange b).countP fun i => Q (L.right.toFun i) (L.left.toFun i)) : Rat)/2

private theorem pair_rank (Q : PairQuery b) (i : Fin b) :
    (pairTerm L Q i).weight ≤ (1:Rat)/(b:Rat) ∧ (pairTerm L Q i).bits.length≤1 := by
  unfold pairTerm
  cases Q (L.left.toFun i) (L.right.toFun i) <;>
    cases Q (L.right.toFun i) (L.left.toFun i) <;>
    simp [mkTerm,Rat.div_def] <;> exact RawColumn.unitWeight_nonneg _

private theorem pair_read (Q : PairQuery b) (i a : Fin b) :
    (pairTerm L Q i).inspects a=true → a=i := by
  unfold pairTerm
  cases Q (L.left.toFun i) (L.right.toFun i) <;>
    cases Q (L.right.toFun i) (L.left.toFun i) <;> simp [mkTerm,TestTerm.inspects]

private theorem pair_score (Q : PairQuery b) (i : Fin b) (ω : Fin b→Bool) :
    (pairTerm L Q i).score ω =
      (b:Rat)⁻¹*indicator (Q (bankSite L ω false i) (bankSite L ω true i)) := by
  unfold pairTerm TestTerm.score
  cases w : ω i <;>
    cases p : Q (L.left.toFun i) (L.right.toFun i) <;>
    cases q : Q (L.right.toFun i) (L.left.toFun i) <;>
    simp [bankSite,FStock.named,FStock.embed,mkTerm,w,p,q,takes,validBit,indicator]

private theorem pair_expectation (Q : PairQuery b) (i : Fin b) :
    expectation fairBit (List.finRange b) ((pairTerm L Q i).score) =
      (b:Rat)⁻¹*((indicator (Q (L.left.toFun i) (L.right.toFun i))+
        indicator (Q (L.right.toFun i) (L.left.toFun i)))/2) := by
  let t := pairTerm L Q i
  have nd : (t.bits.map Prod.fst).Nodup := by
    unfold t pairTerm
    cases Q (L.left.toFun i) (L.right.toFun i) <;>
      cases Q (L.right.toFun i) (L.left.toFun i) <;> simp [mkTerm]
  have sub : t.bits.map Prod.fst⊆List.finRange b := fun x _ => List.mem_finRange x
  change expectation fairBit (List.finRange b) (fun ω => t.weight*indicator (takes t.bits ω))=_
  rw [exp_scale,joint_event fairBit (List.finRange b) t.bits (List.nodup_finRange _) nd sub]
  unfold t pairTerm
  cases p : Q (L.left.toFun i) (L.right.toFun i) <;>
    cases q : Q (L.right.toFun i) (L.left.toFun i) <;>
    simp [mkTerm,indicator,prescribedWeight,fairBit,Rat.div_def] <;> grind

theorem joint_score_count (Q : PairQuery b) (ω : Fin b→Bool) :
    score (pairTerms L Q) ω = (pairCount L Q ω:Rat)*(b:Rat)⁻¹ := by
  unfold score pairTerms pairCount
  rw [List.map_map]
  simp only [Function.comp_def,pair_score]
  rw [rat_sum_map_scale,sum_events,Rat.mul_comm]

theorem joint_mean (Q : PairQuery b) :
    expectation fairBit (List.finRange b) (score (pairTerms L Q)) =
      pairCenter L Q*(b:Rat)⁻¹ := by
  let W := List.finRange b
  have d : score (pairTerms L Q) = fun ω => (W.map fun i => (pairTerm L Q i).score ω).sum := by
    funext ω
    simp only [score,pairTerms,W,List.map_map,Function.comp_def]
  rw [d,expectation_sum,List.map_congr_left (fun i _ => pair_expectation L Q i)]
  rw [rat_sum_map_scale]
  simp only [Rat.div_def]
  rw [List.map_congr_left (fun _ _ => Rat.mul_comm _ (2:Rat)⁻¹)]
  rw [rat_sum_map_scale,rat_sum_map_add,sum_events,sum_events]
  unfold pairCenter
  simp only [W,Rat.div_def]
  rw [Rat.mul_comm (b:Rat)⁻¹ _,Rat.mul_comm (2:Rat)⁻¹ _]

/-- One orientation witness handles every preregistered ordered index
test. Projections and genuine paired products can share the catalogue. -/
theorem choose_joint {ι : Type} (T : List ι) (Q : ι → PairQuery b)
    (K : Nat) (z : Rat) (z0 : 0<z) (big : rawCutoff K z 2≤b) (many : T.length≤b^K) :
    ∃ ω∈outcomes (List.finRange b),∀ i∈T,
      -z < (pairCount L (Q i) ω:Rat)*(b:Rat)⁻¹-pairCenter L (Q i)*(b:Rat)⁻¹ ∧
      (pairCount L (Q i) ω:Rat)*(b:Rat)⁻¹-pairCenter L (Q i)*(b:Rat)⁻¹ < z := by
  have sz : rawCutoff K z (1+(1:Rat)*1)≤b := by
    have h : (1:Rat)+1*1=2 := by grind
    simpa only [h] using big
  obtain ⟨ω,hw,good⟩ := chooseRawUnits K 1 1 z z0 b sz (List.finRange b) fairBit T
    (fun i => pairTerms L (Q i)) (List.nodup_finRange _) (fun a _ => fair_ok a) many
    (fun i _ => by simp [pairTerms,Nat.one_mul])
    (fun i _ t ht => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      exact pair_rank L (Q i) a)
    (fun i _ a _ => by
      rw [pairTerms,List.filter_map,List.length_map]
      apply singleton_count_by_unique _ (List.nodup_finRange _)
      intro x y _ _ h1 h2
      exact (pair_read L (Q i) x a h1).symm.trans (pair_read L (Q i) y a h2))
  exact ⟨ω,hw,fun i hi => by simpa only [joint_score_count,joint_mean] using good i hi⟩

def sideProjection (Q : Fin (hostOrder b) → Bool) (side : Bool) : PairQuery b :=
  fun x y => if side then Q y else Q x

theorem sideProjection_count (Q : Fin (hostOrder b) → Bool) (side : Bool) (ω : Fin b→Bool) :
    pairCount L (sideProjection Q side) ω = count L Q side ω := by
  cases side <;> rfl

theorem sideProjection_center (Q : Fin (hostOrder b) → Bool) (side : Bool) :
    pairCenter L (sideProjection Q side) = (unbanked L Q:Rat)/2 := by
  cases side <;> simp [pairCenter,sideProjection,unbanked,Rat.add_comm]

/-- Genuine paired-index tests of Stage C: the two frozen physical sets
may differ, overlap, and include the same guest-availability factor. -/
noncomputable def pairedPools (H : Graph (hostOrder b))
    (free₁ free₂ : Fin (hostOrder b) → Bool) (Y₁ Y₂ : List (Fin (hostOrder b))) : PairQuery b :=
  fun x y => poolLabel H free₁ Y₁ x && poolLabel H free₂ Y₂ y

/-- The same witness solves earlier one-body tests and the true paired pools;
the latter statement pays the exact conditional, not product, center. -/
theorem choose_pool_catalogue {ι κ : Type} (T : List ι) (U : List κ)
    (H : Graph (hostOrder b)) (Q : ι → Fin (hostOrder b)→Bool) (side : ι→Bool)
    (f₁ f₂ : κ → Fin (hostOrder b)→Bool) (Y₁ Y₂ : κ → List (Fin (hostOrder b)))
    (K : Nat) (z : Rat) (z0 : 0<z) (big : rawCutoff K z 2≤b) (many : T.length+U.length≤b^K) :
    ∃ ω∈outcomes (List.finRange b),
      (∀ i∈T,
        -z < (count L (Q i) (side i) ω:Rat)*(b:Rat)⁻¹-(unbanked L (Q i):Rat)/2*(b:Rat)⁻¹ ∧
        (count L (Q i) (side i) ω:Rat)*(b:Rat)⁻¹-(unbanked L (Q i):Rat)/2*(b:Rat)⁻¹ < z) ∧
      (∀ i∈U,
        let P := pairedPools H (f₁ i) (f₂ i) (Y₁ i) (Y₂ i);
        -z < (pairCount L P ω:Rat)*(b:Rat)⁻¹-pairCenter L P*(b:Rat)⁻¹ ∧
        (pairCount L P ω:Rat)*(b:Rat)⁻¹-pairCenter L P*(b:Rat)⁻¹ < z) := by
  obtain ⟨ω,hw,h⟩ := choose_joint L (T.map Sum.inl ++ U.map Sum.inr)
    (Sum.elim (fun i => sideProjection (Q i) (side i))
      (fun i => pairedPools H (f₁ i) (f₂ i) (Y₁ i) (Y₂ i))) K z z0 big
    (by simpa only [List.length_append,List.length_map] using many)
  exact ⟨ω,hw,fun i hi => by
    simpa only [Sum.elim,sideProjection_count,sideProjection_center] using h (.inl i) (by simp [hi]),
    fun i hi => h (.inr i) (by simp [hi])⟩

/-- Exact realized slot semantics, as used by the subsequent paired-guest
stock: conditional bits build the same positions as the actual side layout. -/
theorem pairCount_relabel (Q : PairQuery b) (ω : Fin b → Bool) :
    pairCount L Q ω = (List.finRange b).countP
      (fun i => Q (FStock.named (relabel L ω) false i) (FStock.named (relabel L ω) true i)) := rfl

/-- For a fixed pairing with one point of a set per pair,
fair orientations can never place both labels in that set.
Thus one-body success cannot certify the global paired baseline. -/
theorem split_pool_center_zero (Q : Fin (hostOrder b) → Bool)
    (split : ∀ i, Q (L.left.toFun i) ≠ Q (L.right.toFun i)) :
    pairCenter L (fun x y => Q x && Q y) = 0 := by
  have off (i : Fin b) : (Q (L.left.toFun i) && Q (L.right.toFun i)) = false := by
    have ne := split i
    cases h₁ : Q (L.left.toFun i) <;> cases h₂ : Q (L.right.toFun i) <;> simp_all
  have off' (i : Fin b) : (Q (L.right.toFun i) && Q (L.left.toFun i)) = false :=
    (Bool.and_comm ..).trans (off i)
  simp [pairCenter,off,off',Rat.add_zero,Rat.div_def]

end BHPT.PathCase.StageG.ConditionalBanks
