module
public import BHPT.PhysicalRegistry

@[expose] public section

/-! The four genuine column menus seen by the pressure theorem: degree
prices, weighted link load, interior probes and both orientations of
the primary plus predecessor ledger. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v exp z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

local notation "Palette" => (X.scaffoldPalette.ground X.hub r)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "Supply" => (T.colors.ink_supply t scale protect Palette)
local notation "Raw" => (T.actualAnchor t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Modest" => (modest_short ready.original ready.nohub ready.fits [Hop.direct] (by decide))
local notation "Val" => (Rat.le_trans (by decide : (0:Rat)≤1) α1)
local notation "DegreeRows" => S.degreeColumns X fit J.order offer Q low D₀ cap tag
local notation "LinkRows" => S.weightedLinkColumns X offer Q low D₀ cap tag
local notation "InteriorRows" => InteriorProbe.menu Palette Stock SColorScale.ink J.seat
  (S.sound crop) ready.fits Supply (And.left C.joint_floor) J.v0
local notation "PairRows" => X.physicalColumns J Palette SColorScale.ink Raw Snap Supply
  (And.left C.joint_floor) cost ready.original J.same Val rate offer Q low D₀ cap Modest small

noncomputable def pressureColumns := (DegreeRows) ++ ((LinkRows) ++ ((InteriorRows) ++ (PairRows)))

local notation "AllRows" => S.pressureColumns crop X T t scale protect r D₀ α α1 rate cap offer
  cost ready fit Q low tag small

theorem pressure_column_count : (AllRows).length≤v+(v+(v^2+(Edge.capacity v*8+v*X.hub.length))) := by
  rw [pressureColumns,List.length_append,List.length_append,List.length_append]
  have one : (DegreeRows).length=v := by simp [degreeColumns]
  have two : (LinkRows).length=v := by simp [weightedLinkColumns]
  rw [one,two,InteriorProbe.menu_count]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (X.physical_column_count J Palette SColorScale.ink Raw Snap Supply (And.left C.joint_floor) cost ready.original
      J.same Val rate offer Q low D₀ cap Modest small) _) _) _

theorem pressure_column_caps {N W a : Nat} (rad : a≤r) (far : a+a≤X.bound.radius)
    (degree : 2*(D₀+1)*Q≤N)
    (interior : 4*((v:Rat)*J.seat.p)^2*C.jointFloor⁻¹*C.jointFloor⁻¹≤(N:Rat))
    (bc : 2*(2*J.M*(Chart+C.jointFloor⁻¹)^2)≤(N:Rat))
    (bo : ((2*(D₀+1):Nat):Rat)*(α*(Q:Rat)*C.jointFloor⁻¹) ≤(N:Rat))
    (bg : ((2*X.gateWidth:Nat):Rat)*(24*Scaffold.gateCost Chart α C.jointFloor)≤(N:Rat))
    (bl : (Q:Rat)*C.jointFloor⁻¹≤(N:Rat))
    (wo : D₀+3≤W) (wg : X.gateWidth+1≤W) :
    ∀ u∈AllRows,X.admissibleTest a N W u := by
  have d : D₀+2≤W := by omega
  intro u m
  rcases List.mem_append.mp m with deg | m
  · have ok := S.degree_columns_eligible X fit J.order offer Q low D₀ cap tag N W a ready.few degree d
    exact ⟨ok.2.1 u deg,ok.2.2.1 u deg,ok.2.2.2 u deg⟩
  rcases List.mem_append.mp m with link | m
  · have ok := S.weighted_link_columns_eligible X offer Q low D₀ cap tag N W a ready.few degree d
    exact ⟨ok.2.1 u link,ok.2.2.1 u link,ok.2.2.2 u link⟩
  rcases List.mem_append.mp m with inside | mem
  · obtain ⟨cal,apart,len⟩ := InteriorProbe.menu_ready Palette Stock SColorScale.ink J.seat
      (S.sound crop) ready.fits Supply (And.left C.joint_floor) J.v0 a rad N ready.few interior u inside
    exact ⟨cal,apart,by rw [len];omega⟩
  exact X.physical_columns_eligible J Palette SColorScale.ink Raw Snap Supply (And.left C.joint_floor)
    cost ready.original J.same Val rate offer Q low D₀ cap Modest small a N W rad
    (Nat.le_trans (Nat.le_add_right _ _) far) ready.few (T.actual_anchor_far t scale protect far)
    bc bo bg bl wo wg u mem

theorem pressure_column_reads (M : BulkSelection offer) {δ e : Rat}
    (paid : ∀ u∈AllRows,u.Read Stock M.d M.k M.ω M.σ δ e) :
    (∀ u∈DegreeRows,u.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ u∈LinkRows,u.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ u∈InteriorRows,u.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ u∈PairRows,u.Read Stock M.d M.k M.ω M.σ δ e) :=
  ⟨fun u h=>paid u (List.mem_append_left _ h),
   fun u h=>paid u (List.mem_append_right _ (List.mem_append_left _ h)),
   fun u h=>paid u (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))),
   fun u h=>paid u (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))⟩

end BHPT.AtomPrep.Decomp.Stage
