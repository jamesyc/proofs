module
public import BHPT.TerminalMarkedPinRead
public import BHPT.TerminalNativePinScore

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinSample TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))

noncomputable def markedPinMenu (D₀ d : Nat) (ε : Rat) (e0 : 0<ε)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (large : ((retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2) :
    List (Alarm B.stock) :=
  (List.finRange v).flatMap fun y => (List.finRange v).map fun z =>
    J.markedPinAlarm B y z D₀ (dyadicOrder v (d+5)) ε e0 hosts degree large

theorem marked_pin_menu_mem (y z : Fin v) (D₀ d : Nat) (ε : Rat) (e0 : 0<ε)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (large : ((retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2) :
    J.markedPinAlarm B y z D₀ (dyadicOrder v (d+5)) ε e0 hosts degree large ∈
      J.markedPinMenu B D₀ d ε e0 hosts degree large := by
  exact List.mem_flatMap.mpr ⟨y,List.mem_finRange y,List.mem_map_of_mem (List.mem_finRange z)⟩

theorem marked_pin_menu_cost (D₀ d : Nat) (ε : Rat) (e0 : 0<ε)
    (hosts : g≤2*v) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (large : ((retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2) :
    ((J.markedPinMenu B D₀ d ε e0 hosts degree large).map Alarm.cost).sum =
      (v:Rat)^2 * ((2:Rat)^dyadicOrder v (d+5))⁻¹ := by
  unfold markedPinMenu
  rw [bulk_sum_flat]
  have point : ∀ y : Fin v,
      (((List.finRange v).map (fun z =>
        J.markedPinAlarm B y z D₀ (dyadicOrder v (d+5)) ε e0 hosts degree large)).map Alarm.cost).sum =
        (v:Rat)*((2:Rat)^dyadicOrder v (d+5))⁻¹ := by
    intro y
    rw [List.map_map]
    change ((List.finRange v).map (fun _ => ((2:Rat)^dyadicOrder v (d+5))⁻¹)).sum=_
    rw [rat_sum_const,List.length_finRange]
  rw [List.map_congr_left (fun y _=>point y),rat_sum_const,List.length_finRange,Rat.pow_succ,
    Rat.pow_one,Rat.mul_assoc]

/-- Every ordered marked pair is enrolled before taking the same ordered
pin allocation used by the incoming and signed pressure tests. -/
theorem take_all_with_marked (c w : Nat) (S : BulkSeed R v c) (V : BulkSeed.Tests R v)
    {L : Fin g→Nat} {z C ρ : Rat} {d : Nat}
    (ready : U.Ready L w v (d+5) z C) (v2 : 2≤v)
    (width : ∀ y,(V y).length≤v^d) (z0 : 0<z)
    (cap : Fin v→Nat) (D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (ε : Rat) (e0 : 0<ε)
    (gap : ∀ y,0<cap y→(cap y:Rat)+ε*(v:Rat)≤B.fixedDrift (fun _ _=>1) y)
    (large : ((retentionScale (2*(D₀+1)) ε*dyadicOrder v (d+5):Nat):Rat)≤ε*(v:Rat)/2)
    (other : List (Alarm B.stock)) (room : (other.map Alarm.cost).sum<23/32) :
    ∃ Q,∃ paid : Joint B.stock Q,
      S.Passed A B V v z C paid ∧
      (∀ y,cap y≤(B.allocation paid).incomingDegree y) ∧
      (∀ a∈other,a.signal Q=false) ∧
      (∀ y x,
        let E := protectedSurvey (D:=D) B.keep y x (fun _=>1)
          (fun _=>⟨by decide,Rat.le_refl⟩) ρ
        B.fixedDrift (J.pinMarkWeight B.keep x) y-ε*(v:Rat)-1<
          J.route.pinned (B.allocation paid) E.q) ∧
      (∀ h j,∃ k∈nativeHubSelectedCopies B.bank B.n B.d B.keep B.tape h.val,
        (B.allocation paid).assigned h j=B.copyName k) := by
  let menu := J.markedPinMenu B D₀ d ε e0 ready.few degree large
  have mcost : (menu.map Alarm.cost).sum≤1/32 := by
    rw [J.marked_pin_menu_cost B D₀ d ε e0 ready.few degree large]
    let h := (2:Rat)^dyadicOrder v (d+5)
    have h0 : 0<h := Rat.pow_pos (by decide)
    have p : v^2≤v^(d+5) := Nat.pow_le_pow_right ready.pos (by omega)
    have q := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.mul_le_mul_left 32 p)
      (PinSample.Meter.poly_cover ready.log_min (d+5)))
    rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow] at q
    change 32*(v:Rat)^2≤h at q
    change (v:Rat)^2*h⁻¹≤1/32
    apply Rat.le_of_mul_le_mul_right _ h0
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt h0),Rat.mul_one]
    grind
  have merged : (((menu++other).map Alarm.cost).sum)<3/4 := by
    rw [List.map_append,List.sum_append]
    grind
  obtain ⟨Q,paid,obs,deg,pass,ids⟩ :=
    S.take_all_with_incoming A B V ready v2 width z0 cap D₀ degree ε e0 gap large _ merged
  refine ⟨Q,paid,obs,deg,fun a ha=>pass a (List.mem_append_right _ ha),?_,ids⟩
  intro y x
  exact J.marked_pin_on_paid_sample B y x D₀ _ ε e0 ready.few degree large paid
    (pass _ (List.mem_append_left _ (J.marked_pin_menu_mem B y x D₀ d ε e0 ready.few degree large))) ρ

end BHPT.AtomPrep.AtomDecomposition.TipBook
