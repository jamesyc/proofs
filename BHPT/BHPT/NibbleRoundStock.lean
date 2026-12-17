module
public import BHPT.NibbleRowLedger
public import BHPT.CoinChoose

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem calibrated_law (S : State G) (mark : Fin m→Rat) (s : Rat) (s0 : 0<s)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (rows : ∀ u, ((markedPositions S [u]).map mark).sum≤1-s) :
    ∀ a,0≤roundLaw S mark s a ∧ roundLaw S mark s a≤1 := by
  intro a
  cases a with
  | inl e => exact law e
  | inr x => exact drop_legal S mark s x s0 (calibrate_from_sum S mark s x law (rows x))

theorem drop_le (S : State G) (mark : Fin m→Rat) (s : Rat) (x : Fin v) (s0 : 0<s)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (row : ((markedPositions S [x]).map mark).sum≤1-s) :
    dropBias S mark s x≤1-s := by
  have upper := (avoid_bounds (markedPositions S [x]) mark (fun e _ => law e)).2.2
  have lower := calibrate_from_sum S mark s x law row
  change noMark S mark x≤1 at upper
  have pos : 0<noMark S mark x := by grind
  have q : 0≤s/noMark S mark x := Rat.mul_nonneg (Rat.le_of_lt s0) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have eq := Rat.div_mul_cancel (a := s) (Rat.ne_of_gt pos)
  have h := Rat.mul_le_mul_of_nonneg_left upper q
  unfold dropBias
  grind

/-- Marking rates include coins of inverse calibration, but not phantom
inactive edges. Inactive positions deliberately carry zero mark rate. -/
theorem calibrated_read_rate (S : State G) (mark : Fin m→Rat) (s : Rat) (x : Fin v)
    (s0 : 0<s) (law : ∀ e,0≤mark e ∧ mark e≤1)
    (inactive : ∀ e,(G.support e).all S.active=false → mark e=0)
    (rows : ∀ u, ((markedPositions S [u]).map mark).sum≤1-s) :
    (((addresses v m).filter fun a => decide (x∈readSites G a)).map (roundLaw S mark s)).sum≤2*(1-s) := by
  unfold addresses
  rw [List.filter_append,List.map_append,List.sum_append]
  simp only [List.filter_map,List.map_map,Function.comp_def]
  change (((List.finRange m).filter fun e => decide (x∈G.support e)).map mark).sum +
    (((List.finRange v).filter fun y => decide (x∈[y])).map (dropBias S mark s)).sum ≤ 2*(1-s)
  have e : (((List.finRange m).filter fun e => decide (x∈G.support e)).map mark).sum=
      ((markedPositions S [x]).map mark).sum := by
    unfold markedPositions
    rw [sum_filter_as_ite,sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    cases a : (G.support e).all S.active
    · simp [touching,a,inactive e a]
    · simp [touching,a]
  rw [e]
  have he : ((List.finRange v).filter fun y => decide (x∈[y])).Perm [x] :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).filter _) (by simp)).mpr (fun y => by
      simp [eq_comm])
  rw [rat_sum_perm he (dropBias S mark s)]
  have h := drop_le S mark s x s0 law (rows x)
  have g := rows x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]
  grind

/-- Finite concentration for the actual row stock conditional test,
with variance expressed entirely through weighted pair incidences. Apply
it to f and its negation to protect both sides of a signed stock row. -/
theorem tracked_tail (S : State G) (x : Fin v) (f : Fin m→Rat) (mark : Fin m→Rat)
    (B : Nat) (B1 : 1≤B) (rank : ∀ e,(G.support e).length=B)
    (s M : Rat) (s0 : 0<s) (s1 : s≤1) (M0 : 0≤M)
    (law : ∀ e,0≤mark e ∧ mark e≤1)
    (inactive : ∀ e,(G.support e).all S.active=false → mark e=0)
    (rows : ∀ u, ((markedPositions S [u]).map mark).sum≤1-s)
    (paired : ∀ y,pairMass (List.finRange m) (addressIncidence S) (fun e => (f e).abs) x y≤M)
    (scale δ : Rat) (scale0 : 0≤scale) (δ0 : 0≤δ) (r : Nat) (rp : 0<r)
    (jump : scale*((B:Rat)*M)≤1/2)
    (var : 2*scale*scale*((B:Rat)*(2*(1-s))*M*(((B-1:Nat):Rat)*rowStock S x (fun e => (f e).abs)))≤1/2) :
    (1+scale*(δ/(r:Rat)))^r*
      expectation (roundLaw S mark s) (addresses v m)
        (upperEvent (survivalScore S (rowTerms S x f))
          (expectation (roundLaw S mark s) (addresses v m) (survivalScore S (rowTerms S x f))) δ)≤2 := by
  apply stock_tail S (rowTerms S x f) (addresses v m) (addresses_nodup v m)
    (roundLaw S mark s) (fun a _ => calibrated_law S mark s s0 law rows a)
    B (2*(1-s)) M (by grind) M0 (fun y => row_siteLoad S x y f ▸ paired y)
    (fun a _ => by cases a with | inl e => exact Nat.le_of_eq (rank e) | inr y => exact B1)
    (fun y => calibrated_read_rate S mark s y s0 law inactive rows) scale δ scale0 δ0 r rp jump
  rw [total_row_siteLoad S x f B rank]
  exact var

end BHPT.Nibble
