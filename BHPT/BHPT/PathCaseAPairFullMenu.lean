module
public import BHPT.PhysicalColumns
public import BHPT.PathCaseAPairPinMenu
public import BHPT.PathCaseAPairDeterministic

@[expose] public section
/-! The actual menu passed to the one common color exposure. Blocked
host pairs need no columns. All live hub links occur exactly as
pre-registered tests, not as a condition on the selected anchors. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (S : SeatPlan R v)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*S.p≤α)
    (A : BulkHubOffer B X.hub) (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (v0 : 0<v) (within : ∀ i,(F i).order≤v)
    {K₁ : Rat} (K0 : 0≤K₁) (cap : ∀ a y z,(S.law a).joint (y,z)≤K₁)
    (y z : Fin v)
local notation "Fee" => hubArrivalCap v q α ρ
local notation "Pin" => X.physicalPinColumn (A:=A) Q I S D₀ degree Fee
    (hub_cap_nonneg q v0 α0 pos) (X.path_opposite_bound S Q I supply pos cost within v0 α0 rate A q low)
local notation "Pri" => X.pathPrimaryColumn S Q I P H supply pos cost within v0 K0 cap
local notation "Gate" => fun y z => X.gateColumn Q I P y z H supply pos S cost base dom α0 rate modest

private theorem calibrate {v g c : Nat} {k N : Nat} {L : BulkColumn v g c}
    (h : 0<L.arity) (k0 : 0<k) (width : L.count≤k*v) (bill : (k:Rat)*((v:Rat)*L.cap)≤(N:Rat)) :
    L.Calibrated N := by
  have bound (d : Nat) (m : d≤k*v) : (d:Rat)*L.cap≤(N:Rat) := by
    have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m) L.cap0
    rw [Rat.natCast_mul,Rat.mul_assoc] at t
    exact Rat.le_trans t bill
  exact ⟨h,bound v (Nat.le_mul_of_pos_left v k0),bound _ width⟩

theorem path_opposite_calibrated (N : Nat) (few : g≤2*v)
    (bill : ((2*(D₀+1):Nat):Rat)*(α*(q:Rat)*ρ⁻¹) ≤(N:Rat)) :
    (Pin y z).Calibrated N := by
  have l : X.hub.length≤2*(D₀+1)*v := by
    apply Nat.le_trans (bulk_roster_length X.hub A.unique D₀ degree)
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ few
  apply calibrate (L:=Pin y z) (k:=2*(D₀+1)) (Nat.zero_lt_succ _) (by omega) l
  change ((2*(D₀+1):Nat):Rat)*((v:Rat)*((v:Rat)⁻¹*(α*(q:Rat))*ρ⁻¹))≤(N:Rat)
  rwa [←Rat.mul_assoc (v:Rat),←Rat.mul_assoc (v:Rat),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0)),Rat.one_mul]

noncomputable def pathPairedColumns (y z : Fin v) : List (BulkColumn v g c) :=
  [Pri y z,Pin y z,Gate y z false,Gate y z true]

variable (hcap : a≤1)


noncomputable def pathActivePairs (f : Edge v) : List (BulkColumn v g c) :=
  if f.low∈Q.banned (.inl f.high) then [] else
    X.pathPairedColumns S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap f.low f.high ++
    X.pathPairedColumns S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap f.high f.low

noncomputable def pathPhysicalColumns : List (BulkColumn v g c) :=
  (Edge.complete v).flatMap (X.pathActivePairs S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap) ++
  (List.finRange v).flatMap (X.linksAt P H A hcap)

local notation "Columns" =>
  X.pathPhysicalColumns S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap hcap
local notation "Quad" => X.pathPairedColumns S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap
local notation "Both" => X.pathActivePairs S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap

theorem path_physical_column_count :
    (Columns).length ≤ Edge.capacity v*8 + v*X.hub.length := by
  unfold pathPhysicalColumns
  rw [List.length_append,←Edge.length_complete]
  apply Nat.add_le_add
  · apply flatMap_length_bound
    intro f _
    unfold pathActivePairs
    split <;> simp [pathPairedColumns]
  · conv => rhs; lhs; rw [←show (List.finRange v).length=v from List.length_finRange]
    apply flatMap_length_bound
    intro z _
    rw [linksAt,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    exact Nat.le_of_eq List.length_attach

variable (d N W : Nat) (rad : d≤r) (sk : d≤X.bound.radius)
    (guest : g≤2*v)
    (slot : ∀ i z,P.staticSlot i z=true →
      ¬Within (hubIncidence (rosterHome X.hub)) (d+d) (.inr i) (.inl z))
    (bc : (2*v:Nat)*pathPrimaryCap v K₁ C ρ≤(N:Rat))
    (bo : ((2*(D₀+1):Nat):Rat)*(α*(q:Rat)*ρ⁻¹) ≤(N:Rat))
    (bg : ((2*X.gateWidth:Nat):Rat)*(24*gateCost C α ρ)≤(N:Rat))
    (bl : (q:Rat)*a⁻¹≤(N:Rat))
    (wo : D₀+3≤W) (wg : X.gateWidth+1≤W)


include rad sk guest slot bc bo bg wo wg in
theorem path_paired_columns_eligible (far : y∉Q.banned (.inl z)) :
    ∀ L∈Quad y z,X.admissibleTest d N W L := by
  have ok : ¬Within (hubIncidence (rosterHome X.hub)) d (.inl z) (.inl y) :=
    fun h=>far (Q.inside _ _ (radius_widen rad h))
  have active (i : Fin g) (m : P.staticSlot i z=true) :
      ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl z) :=
    fun h=>slot i z m (radius_widen (Nat.le_add_right _ _) h)
  have pass (b : Bool) : X.admissibleTest d N W (Gate y z b) :=
    ⟨X.gate_calibrated Q I P y z H supply pos S cost base dom α0 rate modest b N guest bg,
      X.column_far Q I P y z H supply pos S cost base dom α0 rate modest d sk rad ok active b,wg⟩
  intro L m
  simp only [pathPairedColumns,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨NewPrimaryProbe.calibrated Q B I (aux P) S y z _ _ _ N guest bc,
      NewPrimaryProbe.ports_far Q I (aux P) y z d rad ok,by change 2+1≤W;omega⟩
  · exact ⟨X.path_opposite_calibrated S Q I supply pos cost α0 rate A q low D₀ degree v0 within y z N guest bo,
      X.physical_pin_column_far (A:=A) Q I S D₀ degree _ _ _ y z rad ok,wo⟩
  · exact pass false
  · exact pass true

include rad sk guest slot bc bo bg bl wo wg in
theorem path_physical_columns_eligible :
    ∀ L∈Columns,X.admissibleTest d N W L := by
  intro u m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨f,_,t⟩ := List.mem_flatMap.mp m
    unfold pathActivePairs at t
    split at t
    · exact False.elim (List.not_mem_nil t)
    rename_i on
    have good := X.path_paired_columns_eligible S Q I P H supply pos cost base dom α0 rate A
      q low D₀ degree modest v0 within K0 cap
    rcases List.mem_append.mp t with t|t
    · exact good _ _ d N W rad sk guest slot bc bo bg wo wg on _ t
    exact good _ _ d N W rad sk guest slot bc bo bg wo wg (fun i=>on (Q.flip _ _ i)) _ t
  · obtain ⟨z,_,tag⟩ := List.mem_flatMap.mp m
    obtain ⟨h,mem,rfl⟩ := List.mem_map.mp tag
    have far := slot h.val.guest z (List.mem_filter.mp mem).2
    refine ⟨BulkTip.calibrated _ _ v0 q N (low _ h.property) ?_,
      BulkTip.far _ _ ((H.gateLink hcap z).separated true _ _ _ _ _ far),
      by change 2+1≤W;omega⟩
    change (q:Rat)*(1*a⁻¹)≤(N:Rat)
    rwa [Rat.one_mul]

variable {e δ : Rat} (read : ∀ l : BulkColumn v g c,l∈(X.pathPhysicalColumns S Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest v0 within K0 cap hcap) → l.Read B M.d M.k M.ω M.σ δ e)

include read in
theorem path_link_receipts (u : Fin v) (h : X.HostHub) (m : P.staticSlot h.val.guest u=true) :
    H.tested hcap u M h δ e := by
  apply read
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨u,List.mem_finRange _,List.mem_map.mpr
    ⟨h,List.mem_filter.mpr ⟨List.mem_attach ..,m⟩,rfl⟩⟩


include read in
theorem path_edge_receipts (f : Edge v) (on : f.low∉Q.banned (.inl f.high)) :
    (∀ y z,(y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low)→
      (Pin y z).Read B M.d M.k M.ω M.σ δ e ∧
      (Pri y z).Read B M.d M.k M.ω M.σ δ e) ∧
    X.gateTests Q I P H supply pos S cost base dom α0 rate modest M.d M.k M.ω M.σ
      (δ:=δ) (e:=e) f := by
  have one (y z : Fin v) (q : y=f.low ∧ z=f.high ∨ y=f.high ∧ z=f.low)
      (L : BulkColumn v g c) (inRow : L∈Quad y z) : L.Read B M.d M.k M.ω M.σ δ e := by
    apply read
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨f,Edge.mem_complete f,?_⟩
    unfold pathActivePairs
    rw [ite_eq_right on]
    apply List.mem_append.mpr
    rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl inRow
    · exact .inr inRow
  constructor
  · intro y z ordered
    exact ⟨one y z ordered _ (by simp [pathPairedColumns]),one y z ordered _ (by simp [pathPairedColumns])⟩
  · intro y z ordered b
    cases b
    · exact one y z ordered _ (by simp [pathPairedColumns])
    · exact one y z ordered _ (by simp [pathPairedColumns])


end BHPT.AtomPrep.AtomDecomposition.Scaffold
