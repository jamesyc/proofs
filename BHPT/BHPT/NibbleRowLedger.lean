module
public import BHPT.StockConcentration
public import BHPT.NibbleTrackedRows

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

/-- The variance charge at a row's own coordinate vanishes. At another
coordinate it is the *actual* absolute weighted pair-incidence stock. -/
theorem row_siteLoad (S : State G) (x y : Fin v) (f : Fin m→Rat) :
    siteLoad (rowTerms S x f) y =
      pairMass (List.finRange m) (addressIncidence S) (fun e => (f e).abs) x y := by
  unfold siteLoad rowTerms tracked markedPositions pairMass
  rw [List.map_map,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  have nd := G.vertexNodup e
  by_cases z : x=y
  · subst y
    simp [nd.not_mem_erase]
  · have yn : y≠x := fun h => z h.symm
    by_cases ax : (G.support e).all S.active=true <;>
      by_cases mx : x∈G.support e <;> by_cases my : y∈G.support e <;>
      simp [touching,addressIncidence,z,ax,mx,my,List.mem_erase_of_ne yn]

theorem finRange_filter_mem_perm (L : List (Fin v)) (nd : L.Nodup) :
    ((List.finRange v).filter fun y => decide (y∈L)).Perm L :=
  (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).filter _) nd).mpr (fun y => by simp)

/-- Count each rank-B term exactly B−1 times across the sites read by
the tracked row test: neither powers of B nor ambient host size are lost. -/
theorem total_row_siteLoad (S : State G) (x : Fin v) (f : Fin m→Rat) (B : Nat)
    (rank : ∀ e,(G.support e).length=B) :
    ((List.finRange v).map (siteLoad (rowTerms S x f))).sum =
      ((B-1:Nat):Rat)*rowStock S x (fun e => (f e).abs) := by
  let T := rowTerms S x f
  let U := List.finRange v
  let pay (y : Fin v) (t : SurvivalTerm v) := if y∈t.1 then t.2.abs else 0
  change (U.map (fun y => (T.map (pay y)).sum)).sum = _
  rw [rat_sum_map_swap]
  have e : (T.map fun t => (U.map fun y => pay y t).sum).sum =
      (T.map fun t => ((B-1:Nat):Rat)*t.2.abs).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨nd,len,_⟩ := row_term_shape S x f B rank t ht
    have perm := rat_sum_perm (finRange_filter_mem_perm t.1 nd) (fun _ => t.2.abs)
    change (U.map (fun y => if y∈t.1 then t.2.abs else 0)).sum = _
    have eq := sum_filter_as_ite U (fun y => decide (y∈t.1)) (fun _ => t.2.abs)
    simp only [decide_eq_true_eq] at eq
    rw [← eq,perm,rat_sum_const,len]
  rw [e,rat_sum_map_scale]
  unfold T rowTerms rowStock
  simp [Function.comp_def]

/-- The expectation part of the active row recurrence. Coefficients can
be signed; the pair error is paid by the absolute tracked stock. -/
theorem tracked_prediction (S : State G) (x : Fin v) (f : Fin m→Rat) (mark : Fin m→Rat)
    (B : Nat) (rank : ∀ e,(G.support e).length=B)
    (s b : Rat) (s0 : 0<s) (b0 : 0≤b)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (rows : ∀ u, ((markedPositions S [u]).map mark).sum≤1-s)
    (pairs : ∀ u w,u≠w → pairMass (List.finRange m) (addressIncidence S) mark u w≤b) :
    Box (expectation (roundLaw S mark s) (addresses v m) (survivalScore S (rowTerms S x f))-
      s^(B-1)*rowStock S x f)
      (rowStock S x (fun e => (f e).abs)*(((B-1:Nat):Rat)*((B-1:Nat):Rat)*((B-1:Nat):Rat)*b)) := by
  have h := survival_prediction S (rowTerms S x f) (B-1) mark s b s0 b0 law
    (row_term_shape S x f B rank) (fun _ _ u _ => rows u) (fun _ _ u _ w _ ne => pairs u w ne)
  simpa [rowTerms,rowStock,Function.comp_def] using h

end BHPT.Nibble
