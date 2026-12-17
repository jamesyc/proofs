module
public import BHPT.PathCaseAPriorReady
public import BHPT.PathCaseAOrigQuotes
public import BHPT.TerminalPinLowerForecast
public import BHPT.AtomBulkFinishColumnRoster

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor Binary FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (X : U.Scaffold v) {B : BulkPaint v g c} (P : NativeAnchorPaint v g c)
    {a C s : Rat} {ink : Fin c} (S : BulkSnapshot B P ink s C a)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed w v L')
    (dom : D.Recrop U) (modest : U.Modest (U.tariff [.direct]) (24*v))
    (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old) (fit : ∀ i,(F i).order≤v)
    (A : BulkHubOffer B X.hub) (fee : U.Modest R.primaryWeight (24*v))
    (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (D₀ : Nat) (degree : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (tag : Fin c) (cap : a≤1)

def pathDirectColumns (z : Fin v) : List (BulkColumn v g c) :=
  (X.hub.attach.filter (fun h=>P.staticSlot h.val.guest z)).map fun h=>
    (S.directTest cap z h).column (A.active _ h.property)

/-- All four source families are fixed before any P3 draw. No returned
G, selected slot, charged anchor label, or ordered injection is an input. -/
noncomputable def pathPriorColorMenu : List (BulkColumn v g c) :=
  A.incomingMenu D₀ degree tag ++
  (X.wideColumns fee A Q low D₀ degree tag ++
  ((List.finRange v).map (fun z=>R.originalPrimarySlotColumn P z S cost disj fit) ++
  ((List.finRange v).flatMap (fun z=>[X.spineColumn P z S base dom R cost modest true,
      X.spineColumn P z S base dom R cost modest false]) ++
      (List.finRange v).flatMap (X.pathDirectColumns P S A cap))))

theorem path_prior_menu_count :
    (X.pathPriorColorMenu P S cost base dom modest disj fit A fee Q low D₀ degree tag cap).length
      ≤5*v+v*X.hub.length := by
  unfold pathPriorColorMenu
  simp only [List.length_append,A.incoming_menu_size,wideColumns,List.length_map,List.length_finRange]
  have h : ((List.finRange v).flatMap (X.pathDirectColumns P S A cap)).length≤v*X.hub.length := by
    simp only [← List.length_finRange (n:=v)]
    apply flatMap_length_bound
    intro z _
    rw [pathDirectColumns,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_attach)
  have q : ((List.finRange v).flatMap (fun z=>[X.spineColumn P z S base dom R cost modest true,
    X.spineColumn P z S base dom R cost modest false])).length≤v*2 := by
    simp only [← List.length_finRange (n:=v)]
    apply flatMap_length_bound
    intro _ _
    exact Nat.le_refl 2
  omega

theorem path_prior_menu_eligible (N W r : Nat) (few : g≤2*v)
    (rad : r+r≤X.bound.radius)
    (farSlot : ∀ i y,P.staticSlot i y=true→
      ¬Within (hubIncidence (rosterHome X.hub)) (r+r) (.inr i) (.inl y))
    (billIncoming : 2*(D₀+1)≤N) (billWide : 2*(D₀+1)*(24*Q)≤N)
    (billSource : 2*C^2≤(N:Rat))
    (billSpine : ((2*X.gateWidth:Nat):Rat)*(24*C^4)≤(N:Rat))
    (billLink : (Q:Rat)*a⁻¹≤(N:Rat))
    (widthWide : D₀+2≤W) (widthSpine : X.gateWidth+1≤W) (widthLink : 3≤W) :
    ∀ u∈X.pathPriorColorMenu P S cost base dom modest disj fit A fee Q low D₀ degree tag cap,
      u.Calibrated N ∧ u.Far (rosterHome X.hub) r ∧ u.arity+1≤W := by
  intro u m
  rcases List.mem_append.mp m with incoming|m
  · have ⟨cal,far,width⟩ := A.incoming_menu_ready D₀ degree tag few r u incoming
    have fit : ((2*(D₀+1):Nat):Rat)≤(N:Rat) := Rat.natCast_le_natCast.mpr billIncoming
    exact ⟨⟨cal.1,Rat.le_trans cal.2.1 fit,Rat.le_trans cal.2.2 fit⟩,far,by omega⟩
  rcases List.mem_append.mp m with wide|m
  · have h := X.wide_columns_eligible fee A Q low D₀ degree tag N W r few billWide widthWide
    exact ⟨h.2.1 u wide,h.2.2.1 u wide,h.2.2.2 u wide⟩
  rcases List.mem_append.mp m with raw|m
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp raw
    have vp := Rat.natCast_pos.mpr A.order
    have coeff0 := ratio_nonneg (Rat.pow_nonneg (n:=2) S.rate.C0) A.order
    have lim := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few) coeff0
    rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,Rat.mul_comm (v:Rat),
      Rat.div_mul_cancel (Rat.ne_of_gt vp)] at lim
    refine ⟨⟨Nat.lt_add_one 0,?_,Rat.le_trans lim billSource⟩,
      R.original_primary_column_far P y S cost disj fit _ _,by change 2≤W;omega⟩
    change (v:Rat)*(C^2/(v:Rat))≤_
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt vp)]
    have t := Rat.pow_nonneg (n:=2) S.rate.C0
    grind only
  rcases List.mem_append.mp m with spine|link
  · obtain ⟨y,_,h⟩ := List.mem_flatMap.mp spine
    have both (b : Bool) : (X.spineColumn P y S base dom R cost modest b).Calibrated N ∧
        (X.spineColumn P y S base dom R cost modest b).Far (rosterHome X.hub) r ∧
        (X.spineColumn P y S base dom R cost modest b).arity+1≤W := by
      exact ⟨X.spine_calibrated P y S base dom R cost modest b N few billSpine,
        X.spine_column_far P y S base dom R cost modest r (Nat.le_trans (Nat.le_add_right _ _) rad)
          (fun i ok near=>farSlot i y ok (radius_widen (Nat.le_add_right _ _) near)) b,widthSpine⟩
    rcases List.mem_cons.mp h with eq|h
    · subst u; exact both true
    · rw [List.mem_singleton] at h
      subst u; exact both false
  · obtain ⟨y,_,h⟩ := List.mem_flatMap.mp link
    obtain ⟨k,p,rfl⟩ := List.mem_map.mp h
    have h := (List.mem_filter.mp p).2
    refine ⟨BulkTip.calibrated _ _ A.order Q N (low _ k.property) ?_,
      BulkTip.far _ _ ((S.gateLink cap y).separated true _ _ _ _ _ (farSlot _ _ h)),widthLink⟩
    change (Q:Rat)*(1*a⁻¹)≤_
    rwa [Rat.one_mul]

/-- Transfer the finite cardinal/arity bounds to all three ordinary tape
budgets. The same cut controls every column, not one draw per query. -/
theorem path_prior_sample_budgets (N Dread d C₀ j : Nat) (Cpos : 0<C₀) (npos : 0<N)
    (names : B.bank.named (rosterHome X.hub))
    (bound : ∀ x,(rosterIncidence X.hub x).length≤Dread)
    (big : commonAmplificationCutoff (30*C₀^3) (j*3)≤v)
    (rail : let z := C₀*(v.log2.log2+1)^j
      c+1≤2^z ∧ Dread+1≤2^z ∧ B.rounds≤z ∧ d+1≤z ∧ N≤2^z)
    (shape : ∀ y∈X.pathPriorColorMenu P S cost base dom modest disj fit A fee Q low D₀ degree tag cap,
      y.Calibrated N ∧ y.arity+1≤2^(C₀*(v.log2.log2+1)^j)) :
    ∀ y∈X.pathPriorColorMenu P S cost base dom modest disj fit A fee Q low D₀ degree tag cap,
      VerifiedReadBudget (allNativePorts v g) (y.early B) (sampleScale v) ∧
      (∀ k,VerifiedReadBudget (planAddresses (bulkPlanSize B k) B.rounds)
        (y.middle B d k) (sampleScale v)) ∧
      (∀ k ω,VerifiedReadBudget (colorTapeAddresses B.stock (allNativePorts v g))
        (y.late B d k ω) (sampleScale v)) := by
  obtain ⟨cb,Dd,nb,db,Sb⟩ := rail
  intro y h
  exact y.verified B d (rosterHome X.hub) names (rosterIncidence X.hub)
    (roster_incidence_coverage X.hub) Dread bound N A.order npos (shape y h).1
    (bulk_amplifier_from_cutoff C₀ j Cpos v big y.arity c Dread B.rounds d N
      (shape y h).2 cb Dd nb db Sb)

variable (M : BulkSelection A) {δ e : Rat}

theorem path_prior_color_reads (Y : List (BulkColumn v g c))
    (enrolled : X.pathPriorColorMenu P S cost base dom modest disj fit A fee Q low D₀ degree tag cap⊆Y)
    (raw : ∀ y∈Y, Box (scoreOf (y.late B M.d M.k M.ω) M.σ-y.Estimate B) (3*δ+y.cost B*e)) :
    (∀ z,(A.incomingColumn D₀ degree tag z).Read B M.d M.k M.ω M.σ δ e) ∧
    (∀ u∈X.wideColumns fee A Q low D₀ degree tag,u.Read B M.d M.k M.ω M.σ δ e) ∧
    (∀ z,(R.originalPrimarySlotColumn P z S cost disj fit).Read B M.d M.k M.ω M.σ δ e) ∧
    (∀ z b,(X.spineColumn P z S base dom R cost modest b).Read B M.d M.k M.ω M.σ δ e) ∧
    (∀ z h,P.staticSlot h.val.guest z=true→S.tested cap z M h δ e) := by
  have read : ∀ y∈X.pathPriorColorMenu P S cost base dom modest disj fit A fee Q low D₀ degree tag cap,
      y.Read B M.d M.k M.ω M.σ δ e := fun y m=>raw y (enrolled m)
  have readPrior (y) (m : y∈_) : _ := read y (List.mem_append_right _ m)
  refine ⟨fun z=>read _ (List.mem_append_left _ (A.incoming_menu_mem D₀ degree tag z)),
    fun y m=>readPrior y (List.mem_append_left _ m),?_,?_,?_⟩
  · intro z
    exact readPrior _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_finRange z))))
  · intro z b
    apply readPrior
    apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_left
    refine List.mem_flatMap.mpr ⟨z,List.mem_finRange _,?_⟩
    cases b <;> simp
  · intro z h ok
    apply readPrior
    apply List.mem_append_right; apply List.mem_append_right; apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨z,List.mem_finRange _,List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨List.mem_attach ..,ok⟩,rfl⟩⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
