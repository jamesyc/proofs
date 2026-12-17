module
public import BHPT.AtomBulkFinishDoorInvoice

@[expose] public section

/-! Expose the *actual* paired-mark and reserve pressures from the
same preexisting board. Readiness produces population facts only;
this does not settle the board or choose an assignment. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Binary Nibble BulkPattern Decomp PublicBulk
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)
variable {C h n d b t : Nat} {u ε : Rat}

theorem paired_stock
    (tests : List (BulkWatch B.job)) (ready : B.Ready M C h n d b t u ε tests)
    (slots : ∀ i y,B.occupation M i y≤1)
    (physical : ∀ f,B.wholeAt M f≤1) :
    let D₀ := bulkPointConstant K (B.amp^K) B.floor
    let U := B.policyAt M false
    let V := B.policyAt M true
    BulkPressures (U.live B.status B.tape) (U.val B.status B.tape) K t D₀ B.μ ∧
    Nonempty (BulkReserve (U.live B.status B.tape) (V.live B.status B.tape) K D₀ B.μ) := by
  intro D₀ U V
  have N := ready.cutoff
  have tg : bulkTestCutoff K c C h B.amp B.floor B.ε≤v := Nat.le_trans (Nat.le_max_left ..) N
  obtain ⟨_,_,room⟩ := bulk_test_size tg ready.sizes
  have a := coupon B.window.sample B.window.loss U ready.main B.window.static room B.window.slack
  have b := coupon B.window.sample B.window.loss V ready.backup B.window.static room B.window.slack
  have D0 : 0≤D₀ := by
    dsimp [D₀,bulkPointConstant]
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.pow_nonneg (by have := B.window.constant; grind))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos B.bank.positive)))
  have norm : ∀ i,0<(U.menu i).stock B.status B.tape := by
    intro i
    have low := stock_floor B.window.sample B.window.loss (ready.main i) B.window.static room B.window.slack
    exact Rat.not_le.mp (fun h=>Rat.not_le.mpr B.window.min (Rat.le_trans low h))
  have rank (i : Fin D.jobs.length) : (B.job i).free≤K := (bounds (ready.main i).1).1.rank
  have fixed (i : Fin D.jobs.length) : (B.job i).fixed≤2 := (bounds (ready.main i).1).2
  have point := U.points B.status B.tape D₀ B.μ (rowError K B.amp B.floor B.δ B.error) ready.pos D0 B.window.min rank a.hit a.slack a.cap
  have back := V.points B.status B.tape D₀ B.μ (rowError K B.amp B.floor B.δ B.error) ready.pos D0 B.window.min rank b.hit b.slack b.cap
  exact ⟨⟨point,R.attached B.label B.slots B.edges,fun i=>(U.menu i).incident,fixed,
    U.capacity B.status B.tape norm slots physical,ready.guests,R.boundary B.label B.slots B.edges ready.ports⟩,
    ⟨(policyPalette B.cell M).reserve B.status B.tape back fixed
      (fun t x=>R.reserve_degree B.label B.slots B.edges t.1 t.2 x)⟩⟩

end BHPT.AtomPrep.PinMerge.BulkBoard
