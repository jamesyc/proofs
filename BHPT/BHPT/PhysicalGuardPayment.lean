module
public import BHPT.PhysicalGuardCover

@[expose] public section

/-! Charge all guard failures on the final ledger with one complete
guest allowance, one linear-width one-hop capture, and one small
two-hop capture. No factor depending on atom size is introduced. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge PinColor Coins Nibble AtomDecomposition
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {L : Fin g→Nat}
    (Z : NativeAnchorState D v O E) (z : Fin v)
    (X : U.Scaffold v) (price : U.Costed w v L) (dom : D.Recrop U)

noncomputable def hitInvoice (U : AtomDecomposition F K) (p : List Hop) (Y : List (Fin v)) :
    ChargeRow F := fun i x=>U.sourceCost i x*
      (((D i).follow p x).map (fun a=>if Z.cur.label i a∈Y then 1 else 0)).sum

include price dom in
theorem reindex_hit (p : List Hop) (Y : List (Fin v)) :
    U.mass (hitInvoice Z U p Y)=U.mass (onSet (U.tariff p) Z.cur.label Y) := by
  apply congrArg Series
  funext i
  let b (a) := if Z.cur.label i a∈Y then 1 else 0
  have e := Tariff.receipts (U i).anchors (price.anchors i) (U i).anchors (U.sourceCost i)
    ((U i).follow p) (fun _ m _ h => (U i).follow_retained _ (price.previous i) m p _ h) b
  unfold hitInvoice
  rw [dom.same_walk i p,←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold b onSet tariff fixedTest route
  split <;> simp

theorem hit_funds (p : List Hop) (Y : List (Fin v)) (i : Fin g) (x : Fin (F i).order)
    (h : ∃ a∈(D i).follow p x,Z.cur.label i a∈Y) :
    U.sourceCost i x≤hitInvoice Z U p Y i x := by
  obtain ⟨a,m,eq⟩ := h
  apply Nat.le_mul_of_pos_right
  have b := Tariff.point m (fun a=>if Z.cur.label i a∈Y then 1 else 0)
  rw [ite_eq_left eq] at b
  exact b

noncomputable def wholeFault : ChargeRow F :=
  fun i x=>if i∈faultGuests Z z X then U.sourceCost i x else 0

include price in
theorem whole_cost (fit : ∀ i,(F i).order≤v) :
    U.mass (wholeFault Z z X)≤(faultGuests Z z X).length*(6*v) := by
  let L := faultGuests Z z X
  let amount (i : Fin g) := ((U i).anchors.map (U.sourceCost i)).sum
  have e (i : Fin g) : ((U i).anchors.map (wholeFault Z z X i)).sum=
      if i∈L then amount i else 0 := by
    unfold wholeFault
    by_cases m : i∈L
    · change i∈faultGuests Z z X at m
      simp only [L,ite_eq_left m,amount]
    change i∉faultGuests Z z X at m
    simp only [L,ite_eq_right m,DegreeLedger.sum_map_const,Nat.zero_mul]
  have t := DegreeLedger.sum_map_le L amount (fun _=>6*v) (fun i _=> by
    apply Nat.le_trans (U.source_total price i)
    have h := fit i
    have e := (F i).order_eq_size_add_one
    omega)
  rw [DegreeLedger.sum_map_const,Nat.mul_comm] at t
  rw [mass,Orientation.series_map]
  simp only [e]
  let Q := (List.finRange g).filter (fun i=>decide (i∈L))
  have u := Tariff.nodup_le (List.Pairwise.filter (fun i=>decide (i∈L)) (List.nodup_finRange g))
    (show Q⊆L from fun _ m=>of_decide_eq_true (List.mem_filter.mp m).2) amount
  unfold Q at u
  rw [Tariff.filter] at u
  simp only [decide_eq_true_eq] at u
  exact Nat.le_trans u t

include price dom in
theorem total_reject {R : D.Expansion} {c t : Nat} (H : BulkBoard R v c)
    {M : Fin g→Nat} (cost : D.Costed t v M) (good : D.Sound)
    (fit : ∀ i,(F i).order≤v)
    (retain : ∀ i,∀ x∈(D i).skeleton,Z.cur.label i x∈X.occupied i)
    (strict : labelMultiplicity Z.cur.S.charges z<Z.cur.S.hostCap) :
    newBill D (lostFare Z z R.primaryWeight) ≤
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
  have le : ((List.finRange g).map (fun i=>((D i).newOrder.map (loss i)).sum)).sum≤
      U.mass a+U.mass b+U.mass d := by
    simp only [mass,Orientation.series_map,←Graph.sum_map_add]
    apply DegreeLedger.sum_map_le
    intro i _
    rw [←dom.anchors i]
    exact Nat.le_trans (Tariff.nodup_le (good i).newOrder_nodup
      (show (D i).newOrder⊆(D i).anchors from fun _ m=>List.mem_append_right _ m) (loss i))
      (DegreeLedger.sum_map_le _ _ _ (fun x _=>cover i x))
  unfold b d at le
  rw [reindex_hit Z price dom,reindex_hit Z price dom] at le
  have right := Nat.le_trans le (Nat.add_le_add_right
    (Nat.add_le_add_right (whole_cost Z z X price fit) _) _)
  have t := Rat.natCast_le_natCast.mpr right
  have eq (i x) : (loss i x:Rat)=lostFare Z z R.primaryWeight i x := by
    unfold loss lostFare
    split <;> rfl
  simp only [cast_sum_nat,List.map_map,Function.comp_def,eq] at t
  exact t

theorem small_list {k m : Nat} (s : U.SmallCapture k m Z.cur.label) (Y : List (Fin v))
    (short : Y.length≤k) :
    U.mass (onSet (U.tariff [.both,.direct]) Z.cur.label Y)≤m := by
  let T := (List.finRange v).filter (fun x=>decide (x∈Y))
  have h : T∈SmallMenu.hosts v k := SmallMenu.include_filter _ (Nat.le_trans
    (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) (fun _ a=>
      of_decide_eq_true (List.mem_filter.mp a).2)) short)
  have eq : onSet (U.tariff [.both,.direct]) Z.cur.label T=
            onSet (U.tariff [.both,.direct]) Z.cur.label Y := by
    funext i x
    simp only [onSet,T,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  rw [←eq]
  exact s ([.both,.direct],T) (SmallMenu.tested.mpr ⟨by decide,h⟩)

def stopBudget (v r D₀ cap h p q : Nat) :=
  (cap+cap+(D₀+1)^r+(D₀+1)^r*h)*(6*v)+p+q

include price dom in
theorem stops_paid {R : D.Expansion} {c t : Nat} (H : BulkBoard R v c)
    {M : Fin g→Nat} (cost : D.Costed t v M) (good : D.Sound)
    (fit : ∀ i,(F i).order≤v)
    (retain : ∀ i,∀ x∈(D i).skeleton,Z.cur.label i x∈X.occupied i)
    (strict : labelMultiplicity Z.cur.S.charges z<Z.cur.S.hostCap)
    {r pair cap D₀ k m p q : Nat}
    (done : Z.cur.done) (post : Z.ShortReady X.hub r pair cap cap) (pair0 : 0<pair)
    (deg : ∀ i,(rosterIncidence X.hub i).length≤D₀)
    (diag : (D₀+1)^r≤k) (width : (D₀+1)^r+(cap+cap)+(cap+cap)≤m)
    (s : U.SmallCapture k q Z.cur.label)
    (a : ∀ Y : List (Fin v),Y.length≤m→U.mass (onSet (U.tariff [.both]) Z.cur.label Y)≤p) :
    newBill D (lostFare Z z R.primaryWeight) ≤
      (stopBudget v r D₀ cap X.columnCap p q:Rat) := by
  apply Rat.le_trans (total_reject Z z X price dom H cost good fit retain strict)
  have c := faults_short Z z good post deg done X
  have u := a _ (Nat.le_trans (watch_shape Z z good post deg pair0) width)
  have n : (nearList Z z).length≤k := by
    rw [nearList,post.2.2.2.1,post.2.2.2.2.1]
    exact Nat.le_trans (near_hosts_cap _ _ _ _ deg) diag
  exact Rat.natCast_le_natCast.mpr
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ c) u) (small_list Z s _ n))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
