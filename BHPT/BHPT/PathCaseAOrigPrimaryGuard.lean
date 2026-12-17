module
public import BHPT.PhysicalGuardPayment
public import BHPT.PathCaseAOrigDrift

@[expose] public section

/-! Charge all guard failures on the final ledger with one complete
guest allowance, one linear-width one-hop capture, and one small
two-hop capture. No factor depending on atom size is introduced. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge PinColor Coins Nibble AtomDecomposition
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {L : Fin g→Nat}
    (Z : NativeAnchorState U v O E) (z : Fin v)
    (X : U.Scaffold v) (price : U.Costed w v L) (dom : D.Recrop U)

include price dom in
theorem total_original_reject {R : D.Expansion} {c t : Nat} (H : BulkBoard R v c)
    {M : Fin g→Nat} (cost : D.Costed t v M) (good : U.Sound)
    (fit : ∀ i,(F i).order≤v)
    (retain : ∀ i,∀ x∈(U i).skeleton,Z.cur.label i x∈X.occupied i)
    (strict : labelMultiplicity Z.cur.S.charges z<Z.cur.S.hostCap) :
    newBill U (lostFare Z z R.primaryWeight) ≤
      (((faultGuests Z z X).length*(6*v)+
        U.mass (onSet (U.tariff [.both]) Z.cur.label (watched Z z))+
        U.mass (onSet (U.tariff [.both,.direct]) Z.cur.label (nearList Z z)):Nat):Rat) := by
  let loss : ChargeRow F := fun i x=>if z∈guards Z i x then R.primaryWeight i x else 0
  let a := wholeFault Z z X
  let b := hitInvoice Z U [.both] (watched Z z)
  let d := hitInvoice Z U [.both,.direct] (nearList Z z)
  have cover (i x) : loss i x≤a i x+b i x+d i x := by
    unfold loss
    split
    · next h =>
      have ue := primary_dom H cost dom i x
      rw [tariff,fixed_here price i] at ue
      rcases guard_cover Z z X retain strict i x h with paid|paid|paid
      · unfold a wholeFault
        rw [ite_eq_left paid];omega
      · have e : U.sourceCost i x≤b i x := hit_funds Z _ _ i x paid
        omega
      have e : U.sourceCost i x≤d i x := hit_funds Z _ _ i x paid
      omega
    exact Nat.zero_le _
  have le : ((List.finRange g).map (fun i=>((U i).newOrder.map (loss i)).sum)).sum≤
      U.mass a+U.mass b+U.mass d := by
    simp only [mass,Orientation.series_map,←Graph.sum_map_add]
    apply DegreeLedger.sum_map_le
    intro i _
    exact Nat.le_trans (Tariff.nodup_le (good i).newOrder_nodup
      (show (U i).newOrder⊆(U i).anchors from fun _ m=>List.mem_append_right _ m) (loss i))
      (DegreeLedger.sum_map_le _ _ _ (fun x _=>cover i x))
  unfold b d at le
  rw [reindex_hit Z price (path_recrop_refl U),reindex_hit Z price (path_recrop_refl U)] at le
  have right := Nat.le_trans le (Nat.add_le_add_right
    (Nat.add_le_add_right (whole_cost Z z X price fit) _) _)
  have t := Rat.natCast_le_natCast.mpr right
  have eq (i x) : (loss i x:Rat)=lostFare Z z R.primaryWeight i x := by
    unfold loss lostFare
    split <;> rfl
  simp only [cast_sum_nat,List.map_map,Function.comp_def,eq] at t
  exact t

include price dom in
theorem original_stops_paid {R : D.Expansion} {c t : Nat} (H : BulkBoard R v c)
    {M : Fin g→Nat} (cost : D.Costed t v M) (good : U.Sound)
    (fit : ∀ i,(F i).order≤v)
    (retain : ∀ i,∀ x∈(U i).skeleton,Z.cur.label i x∈X.occupied i)
    (strict : labelMultiplicity Z.cur.S.charges z<Z.cur.S.hostCap)
    {r pair cap D₀ k m p q : Nat}
    (done : Z.cur.done) (post : Z.ShortReady X.hub r pair cap cap) (pair0 : 0<pair)
    (deg : ∀ i,(rosterIncidence X.hub i).length≤D₀)
    (diag : (D₀+1)^r≤k) (width : (D₀+1)^r+(cap+cap)+(cap+cap)≤m)
    (s : U.SmallCapture k q Z.cur.label)
    (a : ∀ Y : List (Fin v),Y.length≤m→U.mass (onSet (U.tariff [.both]) Z.cur.label Y)≤p) :
    newBill U (lostFare Z z R.primaryWeight) ≤
      (stopBudget v r D₀ cap X.columnCap p q:Rat) := by
  apply Rat.le_trans (total_original_reject Z z X price dom H cost good fit retain strict)
  have c := faults_short Z z good post deg done X
  have u := a _ (Nat.le_trans (watch_shape Z z good post deg pair0) width)
  have n : (nearList Z z).length≤k := by
    rw [nearList,post.2.2.2.1,post.2.2.2.2.1]
    exact Nat.le_trans (near_hosts_cap _ _ _ _ deg) diag
  exact Rat.natCast_le_natCast.mpr
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ c) u) (small_list Z s _ n))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
