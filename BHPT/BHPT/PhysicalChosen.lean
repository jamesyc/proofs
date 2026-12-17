module
public import BHPT.PhysicalAdmission
public import BHPT.TerminalNativeAnchorCenter

@[expose] public section

/-! Select a single completed anchor path carrying the centered slot
and inner reports, the actual nonhub and physical incident rows,
and the paired signed predecessor residual simultaneously. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p : Rat} {good : (S.result crop).Sound} {A : NativeAnchorState (S.result crop) v O E}
    (run : NativeAnchorRun good p A A.cur.todo)
    (empty : ∀ i,(A.cur.A i).1=0)

theorem select_physical_center
    {offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub}
    (M : BulkSelection offer)
    {pair hostCap load : Nat} (P : NativeAnchorPaint v g 5)
    (rule : run.Consistent (fun Q=>Q.ShortReady X.hub r pair hostCap load)
      (fun Q i h row=>row.tags=(BulkSnapshot.aux P).tags (BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω) M.σ ∧
        row.charge=anchorCharge (S.result crop) i (((S.result crop) i).current (Q.cur.A i).1 h)))
    {L L' : Fin g→Nat} (cost : (S.result crop).Costed w v L)
    {C₀ err ε₀ : Rat} {exp : Nat}
    (ready : S.uncut.Ready L' w v (exp+5) ε₀ C₀)
    (V : BulkSeed.Tests R v) (wide : ∀ y,(V y).length+1≤v^exp)
    (e0 : 0<err) (large : bulkAlarmCutoff K (exp+5) err C₀≤v)
    (feeOne : C.jointFloor⁻¹*α≤C₀) (feeTwo : C.jointFloor⁻¹*α^2≤C₀)
    {c₀ : Nat} (terms : DegreeTerms (S.result crop) v c₀ p)
    (sc : AnchorScale w K v) (l0 : 1≤l)
    {τ τ₂ s κ a₀ : Rat} {ink : Fin 5}
    (snapshot : BulkSnapshot (T.colors.bulkPaint t scale protect) P ink s κ a₀)
    (k : Nat) (τ0 : 0<τ) (τ2 : 0<τ₂)
    (phys : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ (C.jointFloor⁻¹*α))≤v)
    (direct : nativeSignedCutoff 4 τ₂ (BulkPulse.levy 24 48 (2*(C.jointFloor⁻¹*α*κ^3)))≤v)
    (other : List run.Alarm) (room : (other.map NativeAnchorRun.Alarm.cost).sum<11/16) :
    let st := BulkGauge.state (T.colors.bulkPaint t scale protect) M.d M.k M.ω
    let board := X.scaffoldPalette.ground X.hub r
    let paint := T.colors.bulkPaint t scale protect
    let simple := S.paired_price l0 ready.few ready.pos sc ready.fits
    let paired := group_price ready.original ready.fits ready.nohub ready.few ready.pos terms.large
      [.direct] (by decide)
    let one := T.physicalMenu t scale protect r run A.cur.todo_balanced cost α1 rate st M.σ
      terms simple τ0 phys
    let two := J.seat.predecessorMenu board paint SColorScale.ink st M.σ run A.cur.todo_balanced
      cost ready.original J.same (T.colors.ink_supply t scale protect board) C.joint_floor.1
      (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate _ (snapshot.bounded st M.σ) k paired τ2 direct
    ∃ Q hist, ∃ reached : run.Reaches Q hist,
      ∃ far : Q.cur.GuestFar, ∃ home : Q.cur.S.fixedHubs=X.hub, ∃ rad : r≤Q.cur.S.radius,
      Q.ShortReady X.hub r pair hostCap load ∧
      (∀ a∈other,a.fail Q hist=false) ∧
      (∀ a∈one,a.fail Q hist=false) ∧
      (∀ a∈two,a.fail Q hist=false) ∧
      ∀ (δ e ε μ : Rat)
        (win : BulkWindow (Expansion.publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin)
          st M.σ δ e ε μ),
        let H := Expansion.provisionalPressureBoard T t scale protect r run reached empty far home rad
          cost D₀ b α α1 rate cap thin st M.σ δ e ε μ win
        H.Posted P pair hostCap load run ∧
        (∀ i y,Box ((H.census i y _ H.plain_coeffs).update S.uncut run hist) err) ∧
        (∀ i y (q : H.Field Rat),∀ ok : H.coefficients q,q∈V y→
          Box ((H.census i y q ok).update S.uncut run hist) err) ∧
        (∀ i y z, Box ((H.inner i y z).update S.uncut run hist) err) := by
  intro st board paint simple paired one two
  have c₀0 := terms.positive
  have h := terms.few
  have v2 : 2≤v := by omega
  have oneFee : (one.map Alarm.cost).sum<1/8 :=
    T.physical_menu_fee t scale protect r run A.cur.todo_balanced cost α1 rate st M.σ
      terms simple τ0 phys
  have twoFee : (two.map Alarm.cost).sum<1/16 :=
    J.seat.predecessor_menu_fee board paint SColorScale.ink st M.σ run A.cur.todo_balanced
      cost ready.original J.same (T.colors.ink_supply t scale protect board) C.joint_floor.1
      (Rat.le_trans (by decide : (0:Rat)≤1) α1) rate _ (snapshot.bounded st M.σ) k paired τ2 direct v2
  have allFee : ((other++(one++two)).map Alarm.cost).sum<7/8 := by
    rw [List.map_append,List.sum_append,List.map_append,List.sum_append]
    grind only
  obtain ⟨Q,hist,hit,gfar,home,rad,short,passes,rest⟩ :=
    S.select_native_anchor_center crop X T t scale protect r D₀ b α α1 rate cap thin run empty
      st M.σ P rule cost ready V wide e0 large feeOne feeTwo (other++(one++two)) allFee
  exact ⟨Q,hist,hit,gfar,home,rad,short,
    fun _ g => passes _ (List.mem_append_left _ g),
    fun _ g => passes _ (List.mem_append_right _ (List.mem_append_left _ g)),
    fun _ g => passes _ (List.mem_append_right _ (List.mem_append_right _ g)),rest⟩

end BHPT.AtomPrep.Decomp.Stage
