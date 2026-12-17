module
public import BHPT.PhysicalSharedScaffold
public import BHPT.SolPinPaintCatalogue
public import BHPT.SolSlotCatalogue
public import BHPT.SolDirectionCatalogue
public import BHPT.TerminalTailCatalogue

@[expose] public section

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
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)



variable {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "sep" => (4*(t*(d+1))+2)
local notation "star" => TipPlan.floor a C.δ C.κ J.M
local notation "capM" => terminalCoefficientCap star
local notation "raw" => (J.plan.pre T.colors (fun _=>true))
local notation "degY" => ordinaryDegreeRows T t scale protect r α α1 rate cost
local notation "priY" => S.primaryColumns crop X T t scale protect D₀ cap offer cost ready Q low tag
local notation "pinY" => T.weightedPinPaintMenu a a0 a1 tag D₀ cap offer.unique sep
local notation "dirY" => T.weightedDirectionMenu t scale protect a0 a1 sep
local notation "slotY" => T.weightedSlotMenu t scale protect a0 a1 sep
local notation "tailY" => FrozenOrigins.tailMenu raw capM (T.boxed a0 a1) J.v0 (rosterHome X.hub) sep

/-- Full extra pre-draw menu for physical H plus terminal I,
including actual signed terminal weighted pin readings. -/
noncomputable def payoffColumns : List (BulkColumn v g 5) :=
  priY ++ (degY ++ (pinY ++ (dirY ++ (slotY ++ tailY))))

local notation "allY" => S.payoffColumns crop X T t scale protect r D₀ α α1 rate cap
  offer cost ready Q low tag d a0 a1

include T in
theorem tip_list_degree : (S.result crop).idList.length≤v*v := by
  have l := Rat.le_trans C.leaf_le C.stock_le
  have s := Rat.mul_le_mul_of_nonneg_right l (Rat.natCast_nonneg (a:=n))
  rw [Rat.one_mul] at s
  have t : n≤v := by have h := J.order;omega
  apply Rat.natCast_le_natCast.mp
  rw [T.amount,Rat.natCast_mul]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans s (Rat.natCast_le_natCast.mpr t)) Rat.natCast_nonneg

private theorem pay_card {g v : Nat} (v5 : 5≤v) (few : g≤2*v) :
    5*v+(v+(v*v+g*v+(v*v+(g*v+(v*v)*v))))≤v^4 := by
  have h := Nat.mul_le_mul_right v few
  have h₁ := Nat.mul_le_mul_right v v5
  have h₂ := Nat.mul_le_mul_right (v*v) v5
  have h₃ := Nat.mul_le_mul_right (v*(v*v)) v5
  rw [show v^4=v*(v*(v*v)) by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]]
  rw [Nat.mul_assoc] at h
  simp only [Nat.mul_assoc]
  omega

include T in
theorem payoff_count (v5 : 5≤v) : (allY).length≤v^4 := by
  have p := T.weighted_pin_paint_count a a0 a1 tag D₀ cap offer.unique sep
  have d₁ := T.weighted_direction_count t scale protect a0 a1 sep
  have s₁ := T.weighted_slot_count t scale protect a0 a1 sep
  have tail := Nat.le_trans ((raw).tail_menu_size capM (T.boxed a0 a1) J.v0 (rosterHome X.hub) sep)
    (Nat.mul_le_mul_right _ (S.tip_list_degree crop X T))
  have c := S.primary_column_count crop X T t scale protect D₀ cap offer cost ready Q low tag
  have cards : (degY).length=v := by
    exact J.seat.degree_menu_length _ _ _ _ _ _ _ _
  have u := pay_card v5 ready.few
  simp only [payoffColumns,List.length_append]
  omega

private theorem enrolled {N W u p r : Nat} {L : BulkColumn v g 5}
    (q : u≤N) (w : p+1≤W)
    (h : L.Calibrated u ∧ L.Far (rosterHome X.hub) r ∧ L.arity=p) :
    X.admissibleTest r N W L := by
  have z := Rat.natCast_le_natCast.mpr q
  exact ⟨⟨h.1.1,Rat.le_trans h.1.2.1 z,Rat.le_trans h.1.2.2 z⟩,h.2.1,h.2.2.symm ▸ w⟩

local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
theorem payoff_eligible {N W : Nat} (far : sep+sep≤X.bound.radius)
    (billing : 2*(D₀+1)*(24*Q)≤N) (day : 2*Chart^2≤(N:Rat))
    (night : ((2*X.gateWidth:Nat):Rat)*(24*Chart^4)≤(N:Rat))
    (wo : D₀+3≤W) (wg : X.gateWidth+1≤W)
    (room : 6*α/C.jointFloor≤(N:Rat)) (width : 2*(D₀+1)≤N)
    (norm : TipBook.markedSlotNormalizer C≤N) :
    ∀ Y∈allY,X.admissibleTest sep N W Y := by
  intro Y mem
  rcases List.mem_append.mp mem with p|mem
  · exact S.primary_column_caps crop X T t scale protect D₀ cap offer cost ready Q low tag
      far billing day night (by omega) wg Y p
  rcases List.mem_append.mp mem with p|mem
  · have j := (ordinary_degree_eligible T t scale protect r α α1 rate cost N room ready.few).2 Y p
    exact ⟨j.1,j.2.1 _,by rw [j.2.2];omega⟩
  rcases List.mem_append.mp mem with p|mem
  · exact enrolled S X width wo (T.weighted_pin_paint_ready a a0 a1 tag D₀ cap offer.unique sep ready.few Y p)
  rcases List.mem_append.mp mem with p|mem
  · exact enrolled S X norm (by omega) (T.weighted_direction_ready t scale protect a0 a1 sep ready.few Y p)
  rcases List.mem_append.mp mem with p|p
  · exact enrolled S X norm (by omega) (T.weighted_slot_ready t scale protect a0 a1 sep Y p)
  · exact enrolled S X (by omega) (by omega)
      ((raw).tail_menu_blocks capM (T.boxed a0 a1) J.v0 (rosterHome X.hub) sep Y p)

theorem payoff_extract (M : BulkSelection offer)
    (read : ∀ q∈allY,q.Read Stock M.d M.k M.ω M.σ δ e) :
    (∀ q∈priY,q.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ q∈degY,q.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ q∈pinY,q.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ q∈dirY,q.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ q∈slotY,q.Read Stock M.d M.k M.ω M.σ δ e) ∧
    (∀ q∈tailY,q.Read Stock M.d M.k M.ω M.σ δ e) := by
  simp only [payoffColumns,List.mem_append] at read
  exact ⟨fun q m=>read q (.inl m),fun q m=>read q (.inr (.inl m)),
    fun q m=>read q (.inr (.inr (.inl m))),fun q m=>read q (.inr (.inr (.inr (.inl m)))),
    fun q m=>read q (.inr (.inr (.inr (.inr (.inl m))))),
    fun q m=>read q (.inr (.inr (.inr (.inr (.inr m)))))⟩

end BHPT.AtomPrep.Decomp.Stage
