module
public import BHPT.AtomBulkFinishConditional
public import BHPT.AtomSampleAmplifier

@[expose] public section

/-! # A polynomial catalogue of pre-exposure native cylinder tests

For each full job we list every admissible prescription of up to
three positions. We deliberately overcount legal completions, so no
choice of a test may use the exposure tape. All tests have one
common bound on arity and on total rescaled summand capacity. It
gives the three concrete read budgets, including the merge layer.
-/
namespace BHPT.AtomPrep
open Coins Nibble Binary BulkPattern

variable {v g c K d : Nat} {p : Rat}

def bulkPatterns (v : Nat) : Nat→List (BulkPattern v)
  | 0 => [[]]
  | d+1 => (none :: (List.finRange v).map some).flatMap
    (fun t => (bulkPatterns v d).map (List.cons t))

theorem bulk_patterns_count (v d : Nat) :
    (bulkPatterns v d).length≤(v+1)^d := by
  induction d with
  | zero => simp [bulkPatterns]
  | succ d ih =>
    rw [bulkPatterns,Nat.pow_succ,Nat.mul_comm]
    have len : (none :: (List.finRange v).map some).length=v+1 := by simp
    refine Nat.le_trans (flatMap_length_bound _ _ ((v+1)^d) ?_) ?_
    · intro t _
      rw [List.length_map]
      exact ih
    · rw [len];exact Nat.le_refl _

theorem bulk_patterns_complete (H : BulkPattern v) :
    H∈bulkPatterns v H.length := by
  induction H with
  | nil => exact List.mem_singleton_self _
  | cons t H ih =>
    rw [List.length_cons,bulkPatterns]
    refine List.mem_flatMap.mpr ⟨t,?_,List.mem_map.mpr ⟨H,ih,rfl⟩⟩
    cases t <;> simp

theorem bulk_patterns_size {H : BulkPattern v} (m : H∈bulkPatterns v d) :
    H.length=d := by
  induction d generalizing H with
  | zero =>
    obtain rfl := List.mem_singleton.mp m
    rfl
  | succ d ih =>
    obtain ⟨t,_,k⟩ := List.mem_flatMap.mp m
    obtain ⟨W,h,rfl⟩ := List.mem_map.mp k
    exact congrArg Nat.succ (ih h)

namespace PinMerge
variable {S : AtomTemplate v g} {P : BulkPaint v g c} {J : BulkMenu S P}

def bulkCatalogueBound (K : Nat) (α ρ : Rat) : Nat :=
  (bulkPointConstant K (α^K) ρ).ceil.toNat+1

theorem catalogue_dominates (K : Nat) (α ρ : Rat) :
    bulkPointConstant K (α^K) ρ≤(bulkCatalogueBound K α ρ:Rat) := by
  have b : (bulkPointConstant K (α^K) ρ).ceil≤(bulkCatalogueBound K α ρ:Int) := by
    unfold bulkCatalogueBound
    omega
  exact Rat.le_trans Rat.le_ceil (by rw [←Rat.intCast_natCast,Rat.intCast_le_intCast];exact b)

namespace BulkMenu

/-- The common geometric input. Separation is required only on
full legal words; it then automatically holds on every shorter row. -/
def far (J : BulkMenu S P) (home : Fin g→Fin v→Prop) (radius : Nat) : Prop :=
  ∀ X∈labelTuples v S.free,J.legal X=true →
    (J.reads X).Pairwise fun a b => ¬PairWithin (hubIncidence home) radius
      (atomPair (literalPort a.1)) (atomPair (literalPort b.1))

structure Calibrated (J : BulkMenu S P) (K : Nat) (α ρ : Rat) : Prop where
  rank : S.free≤K
  prior : ((v^S.free:Nat):Rat)*J.ideal.cap≤α^K
  floor : ρ≤J.rate

theorem calibrated_steps (J : BulkMenu S P) (R : List (RevealStep v p)) (p0 : 0≤p)
    (size : R.length=S.free) (cap : J.ideal.cap=p^R.length)
    (α ρ : Rat) (α1 : 1≤α) (scaled : (v:Rat)*p≤α)
    (rank : S.free≤K) (floor : ρ≤J.rate) : J.Calibrated K α ρ := by
  refine ⟨rank,?_,floor⟩
  rw [cap,←size]
  exact step_cap_at_rank R p0 α α1 scaled (by rwa [size])

noncomputable def bindWord (J : BulkMenu S P) (H : BulkPattern v) (X : Trace v) :
    Option (BulkSlice J) :=
  if h : H.length=S.free ∧ X.length=holes H ∧ J.legal (plug H X)=true ∧ (pins H).length≤3
    then some ⟨H,h.1,X,h.2.1,h.2.2.1⟩ else none

noncomputable def assignments (J : BulkMenu S P) : List (BulkSlice J) :=
  (bulkPatterns v S.free).flatMap fun H =>
    (labelTuples v (holes H)).filterMap (J.bindWord H)

theorem assignment_count (J : BulkMenu S P) (rank : S.free≤K) (v2 : 2≤v) :
    J.assignments.length≤v^(3*K) := by
  have v0 : 0<v := by omega
  have h1 : (v+1)^S.free≤v^(2*K) := by
    have q : v+1≤v^2 := by
      rw [Nat.pow_two]
      have h := Nat.mul_le_mul_left v v2
      omega
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left q _) (Nat.pow_le_pow_right (Nat.pow_pos v0) rank)
  have h2 := Nat.le_trans (bulk_patterns_count v S.free) h1
  rw [show 3*K=2*K+K by omega,Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (v^K) h2)
  apply flatMap_length_bound
  intro H m
  refine Nat.le_trans (List.length_filterMap_le ..) ?_
  rw [label_tuple_count]
  have s := sizes H
  have l := bulk_patterns_size m
  exact Nat.pow_le_pow_right v0 (by omega)

theorem assignment_mem (C : BulkSlice J) (few : (pins C.shape).length≤3) :
    C∈J.assignments := by
  have m : C.shape∈bulkPatterns v S.free := by rw [←C.full];exact bulk_patterns_complete _
  have e : C.witness∈labelTuples v (holes C.shape) := by
    rw [←C.size]; exact label_tuple_complete C.witness
  exact List.mem_flatMap.mpr ⟨C.shape,m,List.mem_filterMap.mpr ⟨C.witness,e,by
    rw [bindWord,dite_eq_left (show C.shape.length=S.free ∧
      C.witness.length=holes C.shape ∧ J.legal (plug C.shape C.witness)=true ∧
      (pins C.shape).length≤3 from ⟨C.full,C.size,C.legal,few⟩)]⟩⟩

noncomputable def activeRow (C : BulkSlice J) : Option (AtomTupleForecast v g c) :=
  if p : 0<holes C.shape then some (C.forecast p) else none

noncomputable def catalogue (J : BulkMenu S P) : List (AtomTupleForecast v g c) :=
  J.forecast :: J.assignments.filterMap activeRow

theorem catalogue_full (J : BulkMenu S P) : J.forecast∈J.catalogue := List.mem_cons_self ..

theorem catalogue_slice (C : BulkSlice J) (few : (pins C.shape).length≤3) (p : 0<holes C.shape) :
    C.forecast p∈J.catalogue :=
  List.mem_cons_of_mem _ (List.mem_filterMap.mpr
    ⟨C,assignment_mem C few,by rw [activeRow,dite_eq_left p]⟩)

theorem catalogue_count (J : BulkMenu S P) (rank : S.free≤K) (v2 : 2≤v) :
    J.catalogue.length≤v^(3*K+1) := by
  rw [catalogue,List.length_cons,Nat.pow_succ]
  have less := Nat.le_trans (List.length_filterMap_le activeRow J.assignments)
    (assignment_count J rank v2)
  have h := Nat.mul_le_mul_left (v^(3*K)) v2
  have q : 0<v^(3*K) := Nat.pow_pos (by omega)
  omega

theorem catalogue_cases (J : BulkMenu S P) {r : AtomTupleForecast v g c} (m : r∈J.catalogue) :
    r=J.forecast ∨ ∃ C : BulkSlice J,∃ d : 0<holes C.shape,r=C.forecast d := by
  rcases List.mem_cons.mp m with h|h
  · exact .inl h
  · obtain ⟨C,_,q⟩ := List.mem_filterMap.mp h
    unfold activeRow at q
    split at q
    · rename_i h
      exact .inr ⟨C,h,(Option.some.inj q).symm⟩
    · cases q

theorem catalogue_separation (J : BulkMenu S P) {home : Fin g→Fin v→Prop} {radius : Nat}
    (far : J.far home radius) {r : AtomTupleForecast v g c} (m : r∈J.catalogue)
    (X : Trace v) (hx : X∈labelTuples v r.free) (ok : r.legal X=true) :
    (r.tagsAt X).Pairwise fun a b => ¬PairWithin (hubIncidence home) radius
      (atomPair (literalPort a.1)) (atomPair (literalPort b.1)) := by
  rcases J.catalogue_cases m with rfl|⟨C,t,rfl⟩
  · exact far X hx ok
  · have len : (plug C.shape X).length=S.free :=
      (plug_length C.shape (label_tuple_length hx)).trans C.full
    have p : plug C.shape X∈labelTuples v S.free := len ▸ label_tuple_complete _
    exact C.separated t X _ (far _ p ok)

theorem catalogue_credits (J : BulkMenu S P) {α ρ : Rat}
    (base : J.Calibrated K α ρ) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    {r : AtomTupleForecast v g c} (m : r∈J.catalogue) :
    r.tags.length≤2*K+1 ∧ ((v^r.free:Nat):Rat)*r.range≤(bulkCatalogueBound K α ρ:Rat) := by
  have rank : S.free+S.graph.edges.length≤2*K+1 := by
    have e := S.edgeBound;have a := base.rank;omega
  have cap := Rat.le_trans (J.cut_cap _ _ base.rank base.prior ρ0 ρ1 base.floor)
    (catalogue_dominates K α ρ)
  rcases J.catalogue_cases m with rfl|⟨C,t,rfl⟩
  · exact ⟨by rw [J.actual_arity]; exact rank,cap⟩
  · rw [C.budget t]
    exact ⟨Nat.le_trans (C.arity t) rank,cap⟩

end BulkMenu

abbrev MenuItem (P : BulkPaint v g c) := Σ S : AtomTemplate v g,BulkMenu S P

noncomputable def catalogueOf (L : List (MenuItem P)) : List (AtomTupleForecast v g c) :=
  L.flatMap fun t => t.2.catalogue

theorem catalogue_length (L : List (MenuItem P)) (v2 : 2≤v)
    (bound : L.length≤v^d) (r : ∀ t∈L,t.1.free≤K) :
    (catalogueOf L).length≤v^(d+(3*K+1)) := by
  rw [Nat.pow_add]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ bound)
  exact flatMap_length_bound L _ _ (fun t m => t.2.catalogue_count (r t m) v2)

theorem catalogue_envelope (L : List (MenuItem P)) {α ρ : Rat}
    (base : ∀ t∈L,t.2.Calibrated K α ρ) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    {r : AtomTupleForecast v g c} (m : r∈catalogueOf L) :
    r.tags.length≤2*K+1 ∧ ((v^r.free:Nat):Rat)*r.range≤(bulkCatalogueBound K α ρ:Rat) := by
  obtain ⟨t,h,l⟩ := List.mem_flatMap.mp m
  exact t.2.catalogue_credits (base t h) ρ0 ρ1 l

theorem catalogue_coin_costs (L : List (MenuItem P)) {α ρ : Rat} (v0 : 0<v)
    (base : ∀ t∈L,t.2.Calibrated K α ρ) (ρ0 : 0<ρ) (ρ1 : ρ≤1)
    (D n b : Nat)
    (size : bulkReadAmplifier (2*K+1) c D n b*bulkCatalogueBound K α ρ≤sampleScale v)
    {r : AtomTupleForecast v g c} (m : r∈catalogueOf L) :
    let M := (bulkCatalogueBound K α ρ:Rat)
    TupleCreditFits (sampleScale v) (r.widthCap D M,r.totalCap D M) ∧
      TupleCreditFits (sampleScale v) r.colorCredit ∧
      TupleCreditFits (sampleScale v) (r.mergeCredit n b D) := by
  obtain ⟨h,norm⟩ := catalogue_envelope L base ρ0 ρ1 m
  refine actual_tuple_read_credits_fit r v0 D n b (bulkCatalogueBound K α ρ)
    (Nat.succ_pos _) norm (Nat.le_trans ?_ size)
  unfold bulkReadAmplifier
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))))

theorem catalogue_separated (L : List (MenuItem P)) {home : Fin g→Fin v→Prop} {radius : Nat}
    (far : ∀ t∈L,t.2.far home radius)
    {r : AtomTupleForecast v g c} (m : r∈catalogueOf L)
    (X : Trace v) (hx : X∈labelTuples v r.free) (ok : r.legal X=true) :
    (r.tagsAt X).Pairwise fun a b => ¬PairWithin (hubIncidence home) radius
      (atomPair (literalPort a.1)) (atomPair (literalPort b.1)) := by
  obtain ⟨t,h,l⟩ := List.mem_flatMap.mp m
  exact t.2.catalogue_separation (far t h) l X hx ok

def rowError (K : Nat) (α ρ δ e : Rat) : Rat :=
  3*δ+(bulkCatalogueBound K α ρ:Rat)*(((2*K+1:Nat):Rat)*e)

/-- Consume just the joint score conclusion of the actual old-pin
allocation. A later choice of one of the registered menus need not
be independent of the trials or the choice of new anchors. -/
theorem catalogue_outcome (L : List (MenuItem P)) {α ρ δ e : Rat}
    (base : ∀ t∈L,t.2.Calibrated K α ρ) (ρ0 : 0<ρ) (ρ1 : ρ≤1) (e0 : 0≤e)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    (chosen : ∀ r∈catalogueOf L,
      Box (scoreOf (r.colorRows P.stock st) σ-
          r.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^r.free:Nat):Rat)*(r.range*((r.tags.length:Rat)*e))))
    (J : BulkMenu S P) (registered : (⟨S,J⟩ : MenuItem P)∈L) :
    Box (scoreOf (J.forecast.colorRows P.stock st) σ-J.predicted)
        (rowError K α ρ δ e) ∧
      ∀ C : BulkSlice J,(pins C.shape).length≤3→
        C.sampled st σ (rowError K α ρ δ e) := by
  have all (r : AtomTupleForecast v g c) (mem : r∈J.catalogue) :
      Box (scoreOf (r.colorRows P.stock st) σ-
          r.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (rowError K α ρ δ e) := by
    obtain ⟨n,d⟩ := J.catalogue_credits (base _ registered) ρ0 ρ1 mem
    have h := chosen r (List.mem_flatMap.mpr ⟨⟨S,J⟩,registered,mem⟩)
    apply h.weaken
    unfold rowError
    have a := Rat.mul_le_mul_of_nonneg_right d
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := r.tags.length)) e0)
    have b := Rat.mul_le_mul_of_nonneg_left
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr n) e0)
      (Rat.natCast_nonneg (a := bulkCatalogueBound K α ρ))
    rw [←Rat.mul_assoc ((v^r.free:Nat):Rat)]
    exact rat_add_le Rat.le_refl (Rat.le_trans a b)
  exact ⟨all _ J.catalogue_full,fun C few pos =>
    all _ (BulkMenu.catalogue_slice C few pos)⟩

end PinMerge
end BHPT.AtomPrep
