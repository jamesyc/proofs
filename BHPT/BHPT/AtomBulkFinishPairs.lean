module
public import BHPT.AtomBulkFinishTriples

@[expose] public section

/-! Resource-pair bound for the unpadded ordinary assignment hypergraph.
Only the two types of lower-order boundary incidences use the sparse
multiplicity cap. All larger families are paid for by fresh labels. -/
namespace BHPT.AtomPrep
open Coins Nibble Binary
variable {v g j K t : Nat} {S : Fin j → AtomTemplate v g}
    {T : List (AtomChoice S)} {w : Fin T.length → Rat} {D μ : Rat}

def bulkUses (T : List (AtomChoice S)) (u : BulkSite v g j) (f : Fin T.length) : Prop :=
  u∈T[f.val].2.footprint T[f.val].1

theorem bulkJob {a : Fin j} {f : Fin T.length} :
    bulkUses T (jobToken a) f ↔ a=T[f.val].1 := T[f.val].2.exact_job _
theorem bulkSlot {i : Fin g} {x : Fin v} {f : Fin T.length} :
    bulkUses T (freeSlotToken j i x) f ↔ (S T[f.val].1).guest=i ∧ BulkNew T x f :=
  T[f.val].2.exact_guest_slot _ _ _
theorem bulkPhysical {e : Edge v} {f : Fin T.length} :
    bulkUses T (physicalToken j e) f ↔ e∈T[f.val].2.edges :=
  T[f.val].2.exact_physical _ _

private theorem mapped_new_or_fixed (t : AtomChoice S) (u : Fin ((S t.1).free+(S t.1).fixed)) :
    t.2.embedding.toFun u ∈ t.2.slots ∨ t.2.embedding.toFun u ∈ backupFixed (S:=S) t.1 := by
  refine Fin.addCases ?_ ?_ u
  · intro x
    exact Or.inl (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)
  · intro x
    exact Or.inr (List.mem_map.mpr ⟨x,List.mem_finRange _,(t.2.attends x).symm⟩)

theorem bulkEdgeEnds {e : Edge v} {f : Fin T.length} (h : bulkUses T (physicalToken j e) f) :
    BulkSeen T e.low f ∧ BulkSeen T e.high f := by
  obtain ⟨l,_,eq⟩ := List.mem_map.mp (bulkPhysical.mp h)
  rw [←eq]
  unfold Edge.map Edge.ofDistinct
  split
  · exact ⟨mapped_new_or_fixed T[f.val] l.low,mapped_new_or_fixed T[f.val] l.high⟩
  · exact ⟨mapped_new_or_fixed T[f.val] l.high,mapped_new_or_fixed T[f.val] l.low⟩

theorem bulkEdgeFresh (incident : ∀ a,(S a).freeIncident) {e : Edge v} {f : Fin T.length}
    (h : bulkUses T (physicalToken j e) f) :
    BulkNew T e.low f ∨ BulkNew T e.high f := by
  obtain ⟨x,hx⟩ := T[f.val].2.physical_one_role (incident _) (bulkPhysical.mp h)
  have mem : BulkNew T (T[f.val].2.atFree x) f :=
    List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩
  rcases hx with h|h
  · exact Or.inl (h ▸ mem)
  · exact Or.inr (h ▸ mem)

def BulkKind (u : BulkSite v g j) : Prop :=
  (∃ a : Fin j,u=jobToken a) ∨
  (∃ i : Fin g,∃ x : Fin v,u=freeSlotToken j i x) ∨
  (∃ e : Edge v,u=physicalToken j e)

theorem bulkKind_of_uses {u : BulkSite v g j} {f : Fin T.length} (h : bulkUses T u f) :
    BulkKind u := by
  rcases List.mem_cons.mp h with job | tail
  · exact Or.inl ⟨_,job⟩
  rcases List.mem_append.mp tail with edge | slot
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp edge
    exact Or.inr (Or.inr ⟨e,eq.symm⟩)
  · obtain ⟨x,_,eq⟩ := List.mem_map.mp slot
    exact Or.inr (Or.inl ⟨_,x,eq.symm⟩)

/-- Choosing one of the two endpoint labels distinguishing d from e
gives the third required label even when they have a common endpoint. -/
private theorem three_distinct_endpoints (e d : Edge v) (ne : e≠d) :
    ∃ z : Fin v, e.low≠z ∧ e.high≠z ∧ (d.low=z ∨ d.high=z) := by
  by_cases h : e.low≠d.low ∧ e.high≠d.low
  · exact ⟨d.low,h.1,h.2,Or.inl rfl⟩
  have a := e.low_ne_high
  have b := d.low_ne_high
  have c : e.low.val < e.high.val := e.property
  have d' : d.low.val < d.high.val := d.property
  have nq : ¬(e.low=d.low ∧ e.high=d.high) := fun p => ne (Subtype.ext (Prod.ext p.1 p.2))
  exact ⟨d.high,by grind,by grind,Or.inr rfl⟩

namespace BulkPressures

private theorem pairsOfJobs (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (a : Fin j) (u : BulkSite v g j)
    (ne : jobToken a≠u) (kind : BulkKind u)
    (both : ∀ f,P f→bulkUses T (jobToken a) f ∧ bulkUses T u f) :
    bulkMass T w P ≤ 8*R.price := by
  have n := R.price_bounds.1
  rcases kind with ⟨b,rfl⟩ | ⟨i,x,rfl⟩ | ⟨e,rfl⟩
  · have absent : ∀ f∈List.finRange T.length,¬P f := by
      intro f _ hp
      obtain ⟨h,k⟩ := both f hp
      have eq := (bulkJob.mp h).trans (bulkJob.mp k).symm
      exact ne (congrArg jobToken eq)
    rw [bulkMass,bulk_event_zero _ _ _ absent]
    grind
  · refine Rat.le_trans (R.oneJob P a x ?_) (by grind)
    intro f h
    exact ⟨bulkJob.mp (both f h).1,(bulkSlot.mp (both f h).2).2⟩
  · refine Rat.le_trans (bulk_mass_split R.toBulkPoints P (BulkNew T e.low) (BulkNew T e.high)
      (fun f h => bulkEdgeFresh R.incident (both f h).2) R.price R.price ?_ ?_) (by grind)
    · exact R.oneJob _ a e.low (fun f h => ⟨bulkJob.mp (both f h.1).1,h.2⟩)
    · exact R.oneJob _ a e.high (fun f h => ⟨bulkJob.mp (both f h.1).1,h.2⟩)

private theorem pairsOfSlots (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (i : Fin g) (x : Fin v) (u : BulkSite v g j)
    (ne : freeSlotToken j i x≠u) (kind : BulkKind u)
    (both : ∀ f,P f→bulkUses T (freeSlotToken j i x) f ∧ bulkUses T u f) :
    bulkMass T w P ≤ 8*R.price := by
  have n := R.price_bounds.1
  rcases kind with ⟨a,rfl⟩ | ⟨i',y,rfl⟩ | ⟨e,rfl⟩
  · exact R.pairsOfJobs P a _ (Ne.symm ne) (.inr (.inl ⟨i,x,rfl⟩))
      (fun f h => (both f h).symm)
  · by_cases eq : x=y
    · have absent : ∀ f∈List.finRange T.length,¬P f := by
        intro f _ hp
        obtain ⟨h,k⟩ := both f hp
        have q := (bulkSlot.mp h).1.symm.trans (bulkSlot.mp k).1
        exact ne (by rw [eq,q])
      rw [bulkMass,bulk_event_zero _ _ _ absent]
      grind
    · apply Rat.le_trans (R.two P x y eq (.inl i) ?_) (by grind)
      intro f hp
      obtain ⟨h,k⟩ := both f hp
      exact ⟨decide_eq_true (bulkSlot.mp h).1,(bulkSlot.mp h).2,(bulkSlot.mp k).2⟩
  · have pair : ∃ y,x≠y ∧ (e.low=y ∨ e.high=y) := by
      by_cases h : x=e.low
      · exact ⟨e.high,h ▸ e.low_ne_high,Or.inr rfl⟩
      · exact ⟨e.low,h,Or.inl rfl⟩
    obtain ⟨y,nxy,hy⟩ := pair
    apply Rat.le_trans (R.occupiedSlot P i x y nxy ?_) (by grind)
    intro f hp
    obtain ⟨h,k⟩ := both f hp
    obtain ⟨gi,fr⟩ := bulkSlot.mp h
    have q := bulkEdgeEnds k
    exact ⟨gi,fr,hy.elim (fun g => g ▸ q.1) (fun g => g ▸ q.2)⟩

theorem pairEvent (R : BulkPressures T w K t D μ)
    (P : Fin T.length → Prop) (u z : BulkSite v g j)
    (both : ∀ f,P f→u≠z ∧ bulkUses T u f ∧ bulkUses T z f) :
    bulkMass T w P ≤ 8*R.price := by
  by_cases existsP : ∃ f,P f
  · obtain ⟨f,hp⟩ := existsP
    obtain ⟨ne,hu,hz⟩ := both f hp
    have ku := bulkKind_of_uses hu
    have kz := bulkKind_of_uses hz
    have pay := fun f h => (both f h).2
    rcases ku with ⟨a,rfl⟩ | ⟨i,x,rfl⟩ | ⟨e,rfl⟩
    · exact R.pairsOfJobs P a z ne kz pay
    · exact R.pairsOfSlots P i x z ne kz pay
    · rcases kz with ⟨a,rfl⟩ | ⟨i,x,rfl⟩ | ⟨d,rfl⟩
      · exact R.pairsOfJobs P a _ (Ne.symm ne) (bulkKind_of_uses hu)
          (fun f h => (pay f h).symm)
      · exact R.pairsOfSlots P i x _ (Ne.symm ne) (bulkKind_of_uses hu)
          (fun f h => (pay f h).symm)
      · have nd : e≠d := fun eq => ne (congrArg (physicalToken j) eq)
        obtain ⟨y,ly,hy,loc⟩ := three_distinct_endpoints e d nd
        apply R.occupiedTriple P e.low e.high y e.low_ne_high ly hy
        intro f h
        obtain ⟨le,he⟩ := bulkEdgeEnds (pay f h).1
        have q := bulkEdgeEnds (pay f h).2
        exact ⟨le,he,loc.elim (fun g => g ▸ q.1) (fun g => g ▸ q.2)⟩
  · have n := R.price_bounds.1
    rw [bulkMass,bulk_event_zero _ _ _ (fun f _ hp => existsP ⟨f,hp⟩)]
    grind

theorem pair (R : BulkPressures T w K t D μ) (u z : BulkSite v g j) :
    pairMass (List.finRange T.length) (addressIncidence (initial (atomChoiceHypergraph T)))
      (normalizedAtomWeight T w) u z ≤ 8*R.price := by
  let I := addressIncidence (initial (atomChoiceHypergraph T))
  let P := fun f => u≠z ∧ I u f=true ∧ I z f=true
  have h := R.pairEvent P u z (by
    intro f h
    obtain ⟨ne,hu,hz⟩ := h
    refine ⟨ne,?_,?_⟩
    · show u ∈ (atomChoiceHypergraph T).support f
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hu).2
    · show z ∈ (atomChoiceHypergraph T).support f
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hz).2)
  refine Rat.le_trans ?_ h
  unfold pairMass bulkMass eventMass
  apply rat_sum_map_le
  intro f _
  by_cases hp : P f
  · unfold P I at hp ⊢
    rw [ite_eq_left hp,ite_eq_left hp]
    exact Rat.le_refl
  · unfold P I at *
    rw [ite_eq_right hp,ite_eq_right hp]
    exact Rat.le_refl
end BulkPressures


/-- The three different position costs. Written in unscaled form for
the final comparison with the explicit inverse-cubic schedule. -/
theorem bulk_price_scaled {v : Nat} (v0 : 0<v) (K t : Nat) (X : Rat) :
    bulkMassPrice v K t X * (v:Rat) =
      (((t:Rat)+1)*K + (K:Rat)*K + 2*(K:Rat)*K*K)*X := by
  let u := (v:Rat)
  let k := (K:Rat)
  have eq (r : Nat) : BulkJobPrice v K r X * (u^r) = (k^r)*X := by
    have q : 0<((v^r:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos v0)
    unfold u k BulkJobPrice
    rw [←Rat.natCast_pow,←Rat.natCast_pow,Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt q)]
  have h1 := eq 1
  have h2 := eq 2
  have h3 := eq 3
  simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at h1 h2 h3
  have a := congrArg (fun z => ((t:Rat)+1)*z) h1
  have c := congrArg (fun z => 2*z) h3
  unfold bulkMassPrice
  simp only [Rat.natCast_add,Rat.natCast_ofNat,Rat.natCast_mul]
  unfold k u at a h2 c
  grind

def bulkPairPrice (K : Nat) (X : Rat) : Rat :=
  let k := (K:Rat)
  16*(1+k+k*k+2*k*k*k)*X

theorem bulkPairPrice.nonneg (K : Nat) {X : Rat} (X0 : 0≤X) : 0≤bulkPairPrice K X := by
  have k0 : 0≤(K:Rat) := Rat.natCast_nonneg
  have k2 := Rat.mul_nonneg k0 k0
  have k3 := Rat.mul_nonneg k2 k0
  unfold bulkPairPrice
  exact Rat.mul_nonneg (by grind) X0

private theorem bulk_unscale {a b v L : Rat} (h : a*v*L≤b*v)
    (v0 : 0<v) (l0 : 0<L) : a≤b/L := by
  have l := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr v0))
  have v1 := Rat.mul_inv_cancel v (Rat.ne_of_gt v0)
  have le : a*L≤b := by
    rw [show a*v*L = a*L*v by grind, Rat.mul_assoc (a*L) v v⁻¹,
      Rat.mul_assoc b v v⁻¹,v1,Rat.mul_one,Rat.mul_one] at l
    exact l
  have m := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt (Rat.inv_pos.mpr l0))
  rwa [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt l0),Rat.mul_one,←Rat.div_def] at m

theorem bulk_price_small (K t : Nat) {X : Rat} (X0 : 0≤X) (v0 : 0<v) (logs : 16≤v.log2)
    (cap : t*v.log2^3≤v) :
    X/(v:Rat) ≤ bulkPairPrice K X/(v.log2:Rat)^3 ∧
    8*bulkMassPrice v K t X ≤ bulkPairPrice K X/(v.log2:Rat)^3 := by
  let k := (K:Rat)
  let p := k+k*k+2*k*k*k
  let n := (v:Rat)
  let l := (v.log2:Rat)^3
  have n0 : 0<n := Rat.natCast_pos.mpr v0
  have l0 : 0<l := by
    rw [show l=((v.log2^3:Nat):Rat) by rw [Rat.natCast_pow]]
    exact Rat.natCast_pos.mpr (Nat.pow_pos (by omega))
  have h : l≤n := by
    simpa only [l,n,Rat.natCast_pow] using Rat.natCast_le_natCast.mpr (log_cube _ logs)
  have u : (t:Rat)*l≤n := by
    simpa only [l,n,Rat.natCast_pow,Rat.natCast_mul] using Rat.natCast_le_natCast.mpr cap
  have k0 : 0≤k := Rat.natCast_nonneg
  have k2 := Rat.mul_nonneg k0 k0
  have k3 := Rat.mul_nonneg k2 k0
  have kp : k≤p := by unfold p; grind
  have p0 : 0≤p := Rat.le_trans k0 kp
  have pn := Rat.mul_nonneg p0 (Rat.le_of_lt n0)
  have bound : ((t:Rat)*k+p)*l≤2*p*n := by
    have a := Rat.mul_le_mul_of_nonneg_right u k0
    have b := Rat.mul_le_mul_of_nonneg_right kp (Rat.le_of_lt n0)
    have c := Rat.mul_le_mul_of_nonneg_left h p0
    grind
  have pp : bulkPairPrice K X=16*(1+p)*X := by
    unfold bulkPairPrice p k
    grind
  rw [pp]
  constructor
  · refine bulk_unscale (v := n) ?_ n0 l0
    rw [Rat.div_mul_cancel (Rat.ne_of_gt n0)]
    have le := Rat.mul_le_mul_of_nonneg_right (show l≤16*(1+p)*n by grind) X0
    change X*l≤16*(1+p)*X*n
    grind
  · refine bulk_unscale (v := n) ?_ n0 l0
    rw [Rat.mul_assoc 8 _ n,bulk_price_scaled v0]
    have e : ((t:Rat)+1)*K+(K:Rat)*K+2*(K:Rat)*K*K=(t:Rat)*k+p := by unfold p k; grind
    rw [e]
    have b := Rat.mul_le_mul_of_nonneg_right (show 8*(((t:Rat)*k+p)*l)≤16*(1+p)*n by grind) X0
    change 8*(((t:Rat)*k+p)*X)*l≤16*(1+p)*X*n
    grind


/-- The numerical atom threshold. Pairs of distinct attached labels
must satisfy only t log₂(v)^3 ≤ v. Every other cardinality and
normalization here is a direct consequence of the concrete tuple laws. -/
def bulkMatchingCutoff (K d : Nat) (D μ C L ν ε : Rat) : Nat :=
  max (2^16) (bulkTableCutoff K d (bulkPairPrice K (D/μ)) C L ν ε)

/-- The general matching theorem applied to *actual normal and reserve
tables*. The caller checks local point/stock bounds, per-token upper
pressure and the two boundary multiplicities. In particular this result
does not assume any estimate on pairs of resources or any successful
uncovered-job event. -/
theorem realize_bulk_tables (K d : Nat) (D μ C L ν ε : Rat)
    (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε)
    (N : bulkMatchingCutoff K d D μ C L ν ε ≤ v)
    (cap : t*v.log2^3≤v) (R : BulkPressures T w K t D μ)
    (tests : List (BulkWatch S)) (meter : ∀ W∈tests,BulkMeter S C W)
    (many : tests.length ≤ v^d) (U : List (AtomChoice S)) (reserve : BulkReserve T U K L ν) :
    ∃ A : State (atomChoiceHypergraph T),
    ∃ result : BulkReceipt T U A (PinColor.copiesAt v (bulkHostFraction K L ν C ε)),
    ∀ W∈tests, Box (W.cost result.paid.choices -
      W.mean T (normalizedAtomWeight T w)) (ε*(v:Rat)) := by
  obtain ⟨lo,matching⟩ := Nat.max_le.mp N
  have lg : 16≤v.log2 := (Nat.le_log2 (Nat.ne_of_gt R.order)).mpr lo
  have bound := bulk_price_small K t R.scale R.order lg cap
  exact choose_native_bulk K d _ C L ν ε (bulkPairPrice.nonneg K R.scale) C1 L0 ν0 ε0
    v matching S T w tests R.nonnegative R.pos R.nd R.attached R.rank
    (fun f => Rat.le_trans (R.individual (fun a => (R.attached a).1) f) bound.1) R.degree
    (fun x y => Rat.le_trans (R.pair x y) bound.2)
    R.guests meter many U reserve

end BHPT.AtomPrep
