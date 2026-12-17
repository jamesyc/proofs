module
public import BHPT.PhysicalPinCost

@[expose] public section
/-! The actual menu passed to the one common color exposure. Blocked
host pairs need no columns. All live hub links occur exactly as
pre-registered tests, not as a condition on the selected anchors. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r n w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (J : TipBook R X n)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    (A : BulkHubOffer B X.hub) (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')
    (q : Nat) (low : ∀ h∈X.hub,v≤q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (modest : U.Modest (U.tariff [.direct]) (24*v))
    (y z : Fin v)
local notation "Fee" => hubArrivalCap v q α ρ
local notation "Pin" => X.physicalPinColumn (A:=A) Q I J.seat D₀ degree Fee
    (hub_cap_nonneg q J.v0 α0 pos) (X.opposite_bound J Q I supply pos cost α0 rate q low A)
local notation "Pri" => X.primaryColumn J Q I P H supply pos cost
local notation "Gate" => fun y z => X.gateColumn Q I P y z H supply pos J.seat cost base dom α0 rate modest

private theorem calibrate {v g c : Nat} {k N : Nat} {L : BulkColumn v g c}
    (h : 0<L.arity) (k0 : 0<k) (width : L.count≤k*v) (bill : (k:Rat)*((v:Rat)*L.cap)≤(N:Rat)) :
    L.Calibrated N := by
  have bound (d : Nat) (m : d≤k*v) : (d:Rat)*L.cap≤(N:Rat) := by
    have t := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m) L.cap0
    rw [Rat.natCast_mul,Rat.mul_assoc] at t
    exact Rat.le_trans t bill
  exact ⟨h,bound v (Nat.le_mul_of_pos_left v k0),bound _ width⟩

theorem primary_calibrated (N : Nat) (few : g≤2*v)
    (bill : 2*(2*J.M*(C+ρ⁻¹)^2)≤(N:Rat)) :
    (Pri y z).Calibrated N := by
  apply calibrate (L:=Pri y z) (k:=2) (by exact Nat.zero_lt_succ 1) (by decide) few
  change (2:Rat)*((v:Rat)*(2*J.M/(v:Rat)*(C+ρ⁻¹)^2))≤(N:Rat)
  rwa [←Rat.mul_assoc (v:Rat),Rat.mul_comm (v:Rat),
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))]

theorem opposite_calibrated (N : Nat) (few : g≤2*v)
    (bill : ((2*(D₀+1):Nat):Rat)*(α*(q:Rat)*ρ⁻¹) ≤(N:Rat)) :
    (Pin y z).Calibrated N := by
  have l : X.hub.length≤2*(D₀+1)*v := by
    apply Nat.le_trans (bulk_roster_length X.hub A.unique D₀ degree)
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ few
  apply calibrate (L:=Pin y z) (k:=2*(D₀+1)) (Nat.zero_lt_succ _) (by omega) l
  change ((2*(D₀+1):Nat):Rat)*((v:Rat)*((v:Rat)⁻¹*(α*(q:Rat))*ρ⁻¹))≤(N:Rat)
  rwa [←Rat.mul_assoc (v:Rat),←Rat.mul_assoc (v:Rat),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0)),Rat.one_mul]

noncomputable def pairedColumns (y z : Fin v) : List (BulkColumn v g c) :=
  [Pri y z,Pin y z,Gate y z false,Gate y z true]

variable (hcap : a≤1)

def linksAt (z : Fin v) : List (BulkColumn v g c) :=
  (X.hub.attach.filter (fun h => P.staticSlot h.val.guest z)).map fun h =>
    (H.directTest hcap z h).column (A.active _ h.property)

noncomputable def activePairs (f : Edge v) : List (BulkColumn v g c) :=
  if f.low∈Q.banned (.inl f.high) then [] else
    X.pairedColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest f.low f.high ++
    X.pairedColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest f.high f.low

noncomputable def physicalColumns : List (BulkColumn v g c) :=
  (Edge.complete v).flatMap (X.activePairs J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest) ++
  (List.finRange v).flatMap (X.linksAt P H A hcap)

local notation "Columns" =>
  X.physicalColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest hcap
local notation "Quad" => X.pairedColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest
local notation "Both" => X.activePairs J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest

theorem physical_column_count :
    (Columns).length ≤ Edge.capacity v*8 + v*X.hub.length := by
  unfold physicalColumns
  rw [List.length_append,←Edge.length_complete]
  apply Nat.add_le_add
  · apply flatMap_length_bound
    intro f _
    unfold activePairs
    split <;> simp [pairedColumns]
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
    (bc : 2*(2*J.M*(C+ρ⁻¹)^2)≤(N:Rat))
    (bo : ((2*(D₀+1):Nat):Rat)*(α*(q:Rat)*ρ⁻¹) ≤(N:Rat))
    (bg : ((2*X.gateWidth:Nat):Rat)*(24*gateCost C α ρ)≤(N:Rat))
    (bl : (q:Rat)*a⁻¹≤(N:Rat))
    (wo : D₀+3≤W) (wg : X.gateWidth+1≤W)

def admissibleTest (L : BulkColumn v g c) : Prop :=
  L.Calibrated N ∧ L.Far (rosterHome X.hub) d ∧ L.arity+1≤W

include rad sk guest slot bc bo bg wo wg in
theorem paired_columns_eligible (far : y∉Q.banned (.inl z)) :
    ∀ L∈Quad y z,X.admissibleTest d N W L := by
  have ok : ¬Within (hubIncidence (rosterHome X.hub)) d (.inl z) (.inl y) :=
    fun h=>far (Q.inside _ _ (radius_widen rad h))
  have active (i : Fin g) (m : P.staticSlot i z=true) :
      ¬Within (hubIncidence (rosterHome X.hub)) d (.inr i) (.inl z) :=
    fun h=>slot i z m (radius_widen (Nat.le_add_right _ _) h)
  have pass (b : Bool) : X.admissibleTest d N W (Gate y z b) :=
    ⟨X.gate_calibrated Q I P y z H supply pos J.seat cost base dom α0 rate modest b N guest bg,
      X.column_far Q I P y z H supply pos J.seat cost base dom α0 rate modest d sk rad ok active b,wg⟩
  intro L m
  simp only [pairedColumns,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨X.primary_calibrated J Q I P H supply pos cost y z N guest bc,
      NewPrimaryProbe.ports_far Q I (aux P) y z d rad ok,by change 2+1≤W;omega⟩
  · exact ⟨X.opposite_calibrated J Q I supply pos cost α0 rate A q low D₀ degree y z N guest bo,
      X.physical_pin_column_far (A:=A) Q I J.seat D₀ degree _ _ _ y z rad ok,wo⟩
  · exact pass false
  · exact pass true

include rad sk guest slot bc bo bg bl wo wg in
theorem physical_columns_eligible :
    ∀ L∈Columns,X.admissibleTest d N W L := by
  intro u m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨f,_,t⟩ := List.mem_flatMap.mp m
    unfold activePairs at t
    split at t
    · exact False.elim (List.not_mem_nil t)
    rename_i on
    have good := X.paired_columns_eligible J Q I P H supply pos cost base dom α0 rate A
      q low D₀ degree modest
    rcases List.mem_append.mp t with t|t
    · exact good _ _ d N W rad sk guest slot bc bo bg wo wg on _ t
    exact good _ _ d N W rad sk guest slot bc bo bg wo wg (fun i=>on (Q.flip _ _ i)) _ t
  · obtain ⟨z,_,tag⟩ := List.mem_flatMap.mp m
    obtain ⟨h,mem,rfl⟩ := List.mem_map.mp tag
    have far := slot h.val.guest z (List.mem_filter.mp mem).2
    refine ⟨BulkTip.calibrated _ _ J.v0 q N (low _ h.property) ?_,
      BulkTip.far _ _ ((H.gateLink hcap z).separated true _ _ _ _ _ far),
      by change 2+1≤W;omega⟩
    change (q:Rat)*(1*a⁻¹)≤(N:Rat)
    rwa [Rat.one_mul]

variable {e δ : Rat} (read : ∀ l : BulkColumn v g c,l∈(X.physicalColumns J Q I P H supply pos cost base dom α0 rate A q low D₀ degree modest hcap) → l.Read B M.d M.k M.ω M.σ δ e)

include read in
theorem link_receipts (u : Fin v) (h : X.HostHub) (m : P.staticSlot h.val.guest u=true) :
    H.tested hcap u M h δ e := by
  apply read
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨u,List.mem_finRange _,List.mem_map.mpr
    ⟨h,List.mem_filter.mpr ⟨List.mem_attach ..,m⟩,rfl⟩⟩

include read in
theorem edge_receipts (f : Edge v) (openPair : f.low∉Q.banned (.inl f.high)) :
    X.edgePaintRead J Q I P H supply pos cost base dom α0 rate M D₀ degree Fee
      (hub_cap_nonneg q J.v0 α0 pos) (X.opposite_bound J Q I supply pos cost α0 rate q low A)
      modest δ e f := by
  have get (u l : Fin v) (pair : u=f.low ∧ l=f.high ∨ u=f.high ∧ l=f.low) :
      ∀ p∈Quad u l,p.Read B M.d M.k M.ω M.σ δ e := by
    intro p m
    apply read
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨f,Edge.mem_complete f,?_⟩
    rw [activePairs,ite_eq_right openPair]
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ m
  constructor
  · intro u l pair
    exact ⟨get u l pair _ (List.mem_cons_self ..),
      get u l pair _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  · intro u l pair b
    apply get u l pair
    cases b <;> simp [pairedColumns]

end BHPT.AtomPrep.AtomDecomposition.Scaffold
