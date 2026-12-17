module
public import BHPT.PhysicalHubBudget

@[expose] public section

/-! Five columns per destination suffice for the lower ledger.
They are registered before the protection, merge, paint, injection
or anchor choices; they do not depend on their eventual callers. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v (exp+5) z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments

local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "Raw" => (T.actualAnchor t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Modest" => (modest_short ready.original ready.nohub ready.fits [Hop.direct] (by decide))
local notation "One" => X.primary_modest R ready.original cost J.same J.v0 ready.fits
local notation "Dual" => modest_short ready.original X.valid.no_hub ready.fits [Hop.both] (by decide)
local notation "PinRows" => X.wideColumns One offer Q low D₀ cap tag
local notation "DualRows" => X.wideColumns Dual offer Q low D₀ cap tag
local notation "Spine" => fun y=>X.spineColumn Raw y Snap ready.original J.same R cost Modest
local notation "Plant" => fun y=>R.primarySlotColumn Raw y Snap cost (S.sound crop) ready.fits

noncomputable def primaryColumns : List (BulkColumn v g 5) :=
  PinRows ++ (DualRows ++ ((List.finRange v).map Plant ++
    ((List.finRange v).map (fun y=>(Spine) y true) ++ (List.finRange v).map (fun y=>(Spine) y false))))

local notation "All" => S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag

theorem primary_column_count : (All).length=5*v := by
  simp only [primaryColumns,Scaffold.wideColumns,List.length_append,List.length_map,List.length_finRange]
  omega

theorem primary_column_caps {N W a : Nat} (far : a+a≤X.bound.radius)
    (billing : 2*(D₀+1)*(24*Q)≤N) (day : 2*Chart^2≤(N:Rat))
    (night : ((2*X.gateWidth:Nat):Rat)*(24*Chart^4)≤(N:Rat))
    (wo : D₀+2≤W) (wg : X.gateWidth+1≤W) :
    ∀ u∈All,X.admissibleTest a N W u := by
  intro u m
  rcases List.mem_append.mp m with p|m
  · have t := X.wide_columns_eligible One offer Q low D₀ cap tag N W a ready.few billing wo
    exact ⟨t.2.1 u p,t.2.2.1 u p,t.2.2.2 u p⟩
  rcases List.mem_append.mp m with p|m
  · have t := X.wide_columns_eligible Dual offer Q low D₀ cap tag N W a ready.few billing wo
    exact ⟨t.2.1 u p,t.2.2.1 u p,t.2.2.2 u p⟩
  rcases List.mem_append.mp m with p|m
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp p
    refine ⟨⟨Nat.lt_add_one 0,?_,?_⟩,R.primary_column_far Raw y Snap cost (S.sound crop)
      ready.fits _ _,by change 1+1≤W;omega⟩
    · change (v:Rat)*(Chart^2/(v:Rat)) ≤ _
      rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))]
      have t : 0≤Chart^2 := Rat.pow_nonneg (T.actual_spokes t scale protect).C0
      grind only
    change (g:Rat)*(Chart^2/(v:Rat)) ≤ _
    have r := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ready.few)
      ((Plant) y).cap0
    change (g:Rat)*(Chart^2/(v:Rat)) ≤ ((2*v:Nat):Rat)*(Chart^2/(v:Rat)) at r
    rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,Rat.mul_comm (v:Rat),
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))] at r
    exact Rat.le_trans r day
  have both (y : Fin v) (β : Bool) : X.admissibleTest a N W ((Spine) y β) :=
    ⟨X.spine_calibrated Raw y Snap ready.original J.same R cost Modest β N ready.few night,
    X.spine_column_far Raw y Snap ready.original J.same R cost Modest a
      (Nat.le_trans (Nat.le_add_right _ _) far) (fun i=>T.actual_anchor_far t scale protect (Nat.le_trans (Nat.le_add_right _ _) far) i y) β,wg⟩
  rcases List.mem_append.mp m with p|p <;>
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp p <;> apply both

theorem primary_column_reads (M : BulkSelection offer) {δ e : Rat}
    (obs : ∀ u∈All,u.Read Stock M.d M.k M.ω M.σ δ e) :
    (∀ u∈PinRows,u.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ u∈DualRows,u.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ y,((Plant) y).Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ y β,((Spine) y β).Read Stock M.d M.k M.ω M.σ δ e) := by
  refine ⟨fun u p=>obs u (List.mem_append_left _ p),
    fun u p=>obs u (List.mem_append_right _ (List.mem_append_left _ p)),?_,?_⟩
  · intro y
    exact obs _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (f:=Plant) (List.mem_finRange y)))))
  intro y β
  apply obs
  apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right
  cases β
  · exact List.mem_append_right _ (List.mem_map_of_mem (f:=fun y=>(Spine) y false) (List.mem_finRange y))
  exact List.mem_append_left _ (List.mem_map_of_mem (f:=fun y=>(Spine) y true) (List.mem_finRange y))

end BHPT.AtomPrep.Decomp.Stage
