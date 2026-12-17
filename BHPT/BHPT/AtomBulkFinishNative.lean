module
public import BHPT.AtomBulkFinishPairs
public import BHPT.AtomNativeTemplateTags
public import BHPT.AtomFullTagRows
public import BHPT.AtomTraceMask
public import BHPT.AtomIdealTree

@[expose] public section

/-! # Literal tagged ordinary and reserve tables

* The untagged tuple law can come from a genuine ordered sequence of
  finite Markov steps. It is normalized on the full product, before
  collisions are excluded.
* Divide by the deterministic pre-exposure forecast of the true color
  at each literal slot and physical address. On separated legal tuples
  this cancels the whole forecast, not merely a one-coordinate heuristic.
* The realized table is the positive part of that *same* color tape
  restricted to actual embeddings. The reserve and ordinary ledgers
  are disjoint because the tape picks just one color at an address.
  No second trial is made to buy missing jobs.
-/

namespace BHPT.AtomPrep
open Binary Coins Nibble
variable {v g j c k K : Nat} {p : Rat}

theorem bulk_sum_flat {α β : Type} (F : List α) (G : α→List β) (w : β→Rat) :
    ((F.flatMap G).map w).sum = (F.map fun a => ((G a).map w).sum).sum := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- A pointwise prior on the unrestricted ordered words, including
words with repeats. The live weights are constructed later. -/
structure BulkPrior (v d : Nat) where
  mass : List (Fin v)→Rat
  cap : Rat
  cap0 : 0≤cap
  interval : ∀ X,0≤mass X ∧ mass X≤cap
  total : ((labelTuples v d).map mass).sum=1

namespace BulkPrior

/-- Steps are recorded in *reverse exposure order*, like `Trace`. -/
def point : List (RevealStep v p)→List (Fin v)→Rat
  | [],[] => 1
  | [],_::_ => 0
  | _::_,[] => 0
  | A::R,x::X => point R X * A.mass X x

theorem point_interval (p0 : 0≤p) (R : List (RevealStep v p)) (X : List (Fin v)) :
    0≤point R X ∧ point R X≤p^R.length := by
  induction R generalizing X with
  | nil =>
    cases X <;> simp only [point,List.length_nil,Rat.pow_zero] <;> decide
  | cons A R ih =>
    cases X with
    | nil => exact ⟨Rat.le_refl,Rat.pow_nonneg p0⟩
    | cons x X =>
      rw [point,List.length_cons,Rat.pow_succ]
      exact ⟨Rat.mul_nonneg (ih X).1 (A.nonneg X x),
        Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ih X).2 (A.nonneg X x))
          (Rat.mul_le_mul_of_nonneg_left (A.cap X x) (Rat.pow_nonneg p0))⟩

def histories (R : List (RevealStep v p)) : List (WeightedTrace v) :=
  runReveals (R.reverse.map freeStep) [([],1)]

theorem histories_cons (A : RevealStep v p) (R : List (RevealStep v p)) :
    histories (A::R)=reveal (freeStep A) (histories R) := by
  simp only [histories,runReveals,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- Exact equality on *all* tests, so marginal and parent/child laws
from the trace calculation can be used on the tuple enumeration. -/
theorem point_mean (R : List (RevealStep v p)) (f : Trace v→Rat) :
    ((labelTuples v R.length).map (fun X => point R X*f X)).sum =
      traceMean (histories R) f := by
  induction R generalizing f with
  | nil => rfl
  | cons A R ih =>
    rw [histories_cons,trace_bind,List.length_cons,labelTuples,bulk_sum_flat]
    let f' := fun X => ((List.finRange v).map (fun y => A.mass X y*f (y::X))).sum
    change _=traceMean (histories R) f'
    rw [←ih f']
    let term := fun y X => point R X*A.mass X y*f (y::X)
    have eq : (fun y => (((labelTuples v R.length).map (List.cons y)).map
        (fun T => point (A::R) T*f T)).sum) =
        (fun y => ((labelTuples v R.length).map (term y)).sum) := by
      funext y
      rw [List.map_map]
      rfl
    rw [eq,rat_sum_map_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro X _
    unfold f'
    rw [←rat_sum_map_scale]
    exact congrArg List.sum (List.map_congr_left fun y _ => Rat.mul_assoc ..)

theorem histories_one (R : List (RevealStep v p)) : totalTraceMass (histories R)=1 := by
  induction R with
  | nil =>
    change (1:Rat)+0=1
    exact Rat.add_zero _
  | cons A R ih => rw [histories_cons,trace_free_normalized,ih]

def ofSteps (R : List (RevealStep v p)) (p0 : 0≤p) : BulkPrior v R.length where
  mass := point R
  cap := p^R.length
  cap0 := Rat.pow_nonneg p0
  interval := point_interval p0 R
  total := by
    have h := point_mean R (fun _ => 1)
    simp only [Rat.mul_one,←total_trace_is_mean,histories_one] at h
    exact h

theorem cylinder (A : List (FiniteDemand v p)) (p0 : 0≤p) :
    let R := (A.map fun a => a.step).reverse
    ((labelTuples v R.length).map (fun X => point R X *
      indicator (traceConstraint A (fun _ => true) X))).sum≤p^(prescribedCount A) := by
  intro R
  rw [point_mean]
  have e : histories R=runReveals (A.map fun d => freeStep d.step) [([],1)] := by
    simp only [histories,R,List.reverse_reverse,List.map_map,Function.comp_def]
  rw [e,trace_constraint_probability]
  exact reveal_from_empty p0 A

/-- Converting a uniform per-step cap p ≤ α / v into an actual
constant independent of v for the untagged total credit. -/
theorem ofSteps_cap (R : List (RevealStep v p)) (p0 : 0≤p)
    (α : Rat) (rate : (v:Rat)*p≤α) :
    ((v^R.length:Nat):Rat)*(ofSteps R p0).cap ≤ α^R.length := by
  have q : 0≤(v:Rat)*p := Rat.mul_nonneg Rat.natCast_nonneg p0
  have a0 : 0≤α := Rat.le_trans q rate
  change ((v^R.length:Nat):Rat)*(p^R.length)≤_
  rw [Rat.natCast_pow]
  induction R with
  | nil => simp only [List.length_nil,Rat.pow_zero,Rat.mul_one,Rat.le_refl]
  | cons A R ih =>
    simp only [List.length_cons,Rat.pow_succ]
    have h := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih q)
      (Rat.mul_le_mul_of_nonneg_left rate (Rat.pow_nonneg a0))
    refine Rat.le_trans ?_ h
    grind

end BulkPrior

namespace PinMerge

/-- This part is fixed before the protection and merge trials. -/
structure BulkPaint (v g c : Nat) where
  bank : NativeBank v g
  rounds : Nat
  stock : NativePort v g → ColorStock c
  keepRate : NativePort v g → Rat

abbrev BulkColor (v g c : Nat) := NativePort v g × Fin c
abbrev BulkStatus (v g : Nat) := NativePort v g → VacancyState
abbrev BulkTape (v g c : Nat) := ColorAddress (NativePort v g) c → Bool

def BulkPaint.density (P : BulkPaint v g c) (z : BulkColor v g c) : Rat :=
  expectation P.keepRate (allNativePorts v g)
    (nativeColorForecast P.bank P.rounds z.1 (P.stock z.1) z.2)

def BulkPaint.color (P : BulkPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (a : NativePort v g) : Option (Fin c) :=
  (P.stock a).finiteChoice (st a) (fun x => σ (a,x))

/-- The placement is allowed to have additional late bans. They are
charged on the actual tape, not baked into the public prediction.
When earlier occupancy forbids every requested color, this cost is zero. Free positions, edges, and anchor labels are unchanged. -/
def beforeActivation (S : AtomTemplate v g) : AtomTemplate v g :=
  { S with slotOK := fun _ => true, edgeOK := fun _ => true }

noncomputable def provisionalReads (S : AtomTemplate v g) (v0 : 0<v) (inc : S.freeIncident)
    (slot : Fin S.free → Fin c) (edge : Edge (S.free+S.fixed) → Fin c) (X : Trace v) :
    List (BulkColor v g c) :=
  (nativeAtomTagPlan (beforeActivation S) v0 inc slot edge).map
    (fun t => (t.1.port X,t.2))

noncomputable def provisionalLegal (S : AtomTemplate v g) (mask : Trace v→Bool) (X : Trace v) :=
  (tupleRealization (beforeActivation S) X).isSome && mask X

/-- The ideal point law, the graph and the finite palette. The rate
floor is needed only where the pre-exposure geometric mask is true.
The expression below uses the *actual* dyadic forecast at each port. -/
structure BulkMenu (S : AtomTemplate v g) (P : BulkPaint v g c) where
  order : 0<v
  positive : 0<S.free
  incident : S.freeIncident
  slot : Fin S.free → Fin c
  edge : Edge (S.free+S.fixed) → Fin c
  mask : Trace v→Bool
  ideal : BulkPrior v S.free
  rate : Rat
  rate0 : 0<rate
  room : ∀ X, provisionalLegal S mask X=true →
    ∀ a∈provisionalReads S order incident slot edge X,rate≤P.density a

variable {S : AtomTemplate v g} {P : BulkPaint v g c}

private theorem product_lower_rate {α : Type} (T : List α) (f : α→Rat) (b : Rat) (b0 : 0≤b)
    (lower : ∀ x∈T,b≤f x) : b^T.length≤(T.map f).prod := by
  induction T with
  | nil => rw [List.length_nil,Rat.pow_zero,List.map_nil,List.prod_nil]; exact Rat.le_refl
  | cons x T ih =>
    have u := lower x (List.mem_cons_self ..)
    have k := ih (fun y hy => lower y (List.mem_cons_of_mem x hy))
    rw [List.length_cons,Rat.pow_succ,Rat.mul_comm _ b,List.map_cons,List.prod_cons]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u (Rat.pow_nonneg b0))
      (Rat.mul_le_mul_of_nonneg_left k (Rat.le_trans b0 u))

namespace BulkMenu

noncomputable abbrev reads (J : BulkMenu S P) :=
  provisionalReads S J.order J.incident J.slot J.edge
noncomputable abbrev legal (J : BulkMenu S P) := provisionalLegal S J.mask

theorem read_count (J : BulkMenu S P) (X : Trace v) :
    (J.reads X).length = S.free + S.graph.edges.length := by
  simp only [reads,provisionalReads,List.length_map,nativeAtomTagPlan,List.length_append,
    List.length_finRange,List.length_attach]
  rfl

noncomputable def rateProduct (J : BulkMenu S P) (X : Trace v) : Rat :=
  ((J.reads X).map P.density).prod

def minProduct (J : BulkMenu S P) : Rat := J.rate^(S.free+S.graph.edges.length)

theorem minProduct_pos (J : BulkMenu S P) : 0<J.minProduct := Rat.pow_pos J.rate0

theorem minProduct_le (J : BulkMenu S P) {X : Trace v} (ok : J.legal X=true) :
    J.minProduct ≤ J.rateProduct X := by
  have p := product_lower_rate (J.reads X) P.density J.rate (Rat.le_of_lt J.rate0) (J.room X ok)
  rwa [read_count] at p

def range (J : BulkMenu S P) : Rat := J.ideal.cap/J.minProduct

theorem range_nonneg (J : BulkMenu S P) : 0≤J.range :=
  Rat.mul_nonneg J.ideal.cap0 (Rat.le_of_lt (Rat.inv_pos.mpr J.minProduct_pos))

noncomputable def compensated (J : BulkMenu S P) (X : Trace v) : Rat :=
  if J.legal X then J.ideal.mass X / J.rateProduct X else 0

theorem compensated_bounds (J : BulkMenu S P) (X : Trace v) :
    0≤J.compensated X ∧ J.compensated X≤J.range := by
  unfold compensated
  split
  · rename_i ok
    have den := J.minProduct_le ok
    have n := J.minProduct_pos
    have d : 0<J.rateProduct X := by grind
    obtain ⟨a,b⟩ := J.ideal.interval X
    have le := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (Rat.inv_pos.mpr n))
    exact ⟨Rat.mul_nonneg a (Rat.le_of_lt (Rat.inv_pos.mpr d)),
      Rat.le_trans (div_le_of_denominator a n den) le⟩
  · exact ⟨Rat.le_refl,J.range_nonneg⟩

noncomputable def forecast (J : BulkMenu S P) : AtomTupleForecast v g c :=
  nativeAtomForecast (beforeActivation S) J.order J.positive J.incident J.slot J.edge
    J.mask J.compensated J.range J.range_nonneg (fun X => by
      obtain ⟨a,b⟩ := J.compensated_bounds X
      have k := J.range_nonneg
      exact ⟨by grind,b⟩)

theorem actual_arity (J : BulkMenu S P) : J.forecast.tags.length =
    S.free + S.graph.edges.length := by
  have h := J.read_count []
  unfold reads provisionalReads at h
  rw [List.length_map] at h
  exact h

theorem cancel_density (J : BulkMenu S P) (X : Trace v) (ok : J.legal X=true) :
    J.compensated X * J.rateProduct X = J.ideal.mass X := by
  have n := J.minProduct_pos
  have h := J.minProduct_le ok
  rw [compensated,ite_eq_left ok]
  exact Rat.div_mul_cancel (by grind)

noncomputable def predicted (J : BulkMenu S P) : Rat :=
  J.forecast.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate

theorem predicted_eq (J : BulkMenu S P) :
    J.predicted = ((labelTuples v S.free).map
      (fun X => if J.legal X then J.ideal.mass X else 0)).sum := by
  change ((labelTuples v S.free).map
    (fun X => if J.legal X then J.compensated X*J.rateProduct X else 0)).sum=_
  apply congrArg List.sum
  apply List.map_congr_left
  intro X _
  cases h : J.legal X
  · rfl
  · rw [ite_eq_left rfl,ite_eq_left rfl]
    exact J.cancel_density X h

noncomputable def rejects (J : BulkMenu S P) :=
  (labelTuples v S.free).filter (fun X => !(J.legal X))

theorem prediction_loss (J : BulkMenu S P) :
    0≤1-J.predicted ∧ 1-J.predicted≤(J.rejects.length:Rat)*J.ideal.cap := by
  have split : ((labelTuples v S.free).map J.ideal.mass).sum =
      J.predicted + (J.rejects.map J.ideal.mass).sum := by
    rw [predicted_eq,rejects,sum_filter_as_ite,←rat_sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro X _
    cases h : J.legal X <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false,Rat.zero_add,Rat.add_zero]
  rw [J.ideal.total] at split
  have a := sum_nonneg J.rejects J.ideal.mass (fun X _ => (J.ideal.interval X).1)
  have b := rat_sum_map_le J.rejects J.ideal.mass (fun _ => J.ideal.cap)
    (fun X _ => (J.ideal.interval X).2)
  rw [rat_sum_const] at b
  exact ⟨by grind,by grind⟩

end BulkMenu

variable (st : BulkStatus v g) (σ : BulkTape v g c)

/-- A product of actual palette indicators is binary. A nonzero term
forces the selected color at *every* mentioned address. -/
private theorem actual_product (P : BulkPaint v g c) (L : List (BulkColor v g c)) :
    let h := productValue (L.map (colorTapeTag P.stock st)) σ
    h=0 ∨ (h=1 ∧ ∀ z∈L,P.color st σ z.1=some z.2) := by
  unfold productValue
  induction L with
  | nil => exact .inr ⟨rfl,by simp⟩
  | cons z L ih =>
    simp only [List.map_cons,List.prod_cons]
    change indicator (decide (P.color st σ z.1=some z.2))*_ = 0 ∨
      (indicator (decide (P.color st σ z.1=some z.2))*_ = 1 ∧ _)
    by_cases h : P.color st σ z.1=some z.2
    · simp only [indicator,decide_eq_true h,ite_true,Rat.one_mul]
      rcases ih with ih|⟨e,ok⟩
      · exact .inl ih
      · refine .inr ⟨e,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|t
        · exact h
        · exact ok w t
    · exact .inl (by simp [indicator,h,Rat.zero_mul])

namespace BulkMenu
variable (J : BulkMenu S P)

noncomputable def realWeight (X : Trace v) : Rat :=
  if J.legal X then J.compensated X *
    productValue ((J.reads X).map (colorTapeTag P.stock st)) σ else 0

theorem realized_eq (X : Trace v) :
    J.realWeight st σ X = 0 ∨
      (J.realWeight st σ X=J.compensated X ∧ J.legal X=true ∧
        ∀ z∈J.reads X,P.color st σ z.1=some z.2) := by
  unfold realWeight
  split
  · rename_i h
    rcases actual_product st σ P (J.reads X) with z|⟨e,ok⟩
    · exact .inl (by rw [z,Rat.mul_zero])
    · exact .inr ⟨by rw [e,Rat.mul_one],h,ok⟩
  · exact .inl rfl

theorem realWeight_bounds (X : Trace v) :
    0≤J.realWeight st σ X ∧ J.realWeight st σ X≤J.range := by
  rcases J.realized_eq st σ X with z|⟨e,_⟩
  · rw [z]; exact ⟨Rat.le_refl,J.range_nonneg⟩
  · rw [e]; exact J.compensated_bounds X

theorem tape_on {X : Trace v} (h : 0<J.realWeight st σ X) :
    ∀ z∈J.reads X,P.color st σ z.1=some z.2 := by
  rcases J.realized_eq st σ X with z|⟨_,_,ok⟩
  · exact False.elim (Rat.ne_of_gt h z)
  · exact ok

theorem tape_slot (R : AtomRealization S) (h : 0<J.realWeight st σ R.tuple)
    (x : Fin S.free) : P.color st σ (guestSlotPort S.guest (R.atFree x))=some (J.slot x) := by
  apply J.tape_on st σ h (guestSlotPort S.guest (R.atFree x),J.slot x)
  apply List.mem_map.mpr
  refine ⟨(actualSlotTag (beforeActivation S) J.order x,J.slot x),
    List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩),?_⟩
  have d : R.tuple[x.val]?=some (R.atFree x) := by
    rw [List.getElem?_eq_getElem (by rw [R.tuple_length]; exact x.isLt)]
    simp only [AtomRealization.tuple,List.getElem_ofFn,AtomRealization.atFree]
  simp only [actualSlotTag,d,Option.getD_some]
  rfl

theorem tape_edge (R : AtomRealization S) (h : 0<J.realWeight st σ R.tuple)
    (e : Edge (S.free+S.fixed)) (he : e∈S.graph.edges) :
    P.color st σ (physicalPort (Edge.map R.embedding e))=some (J.edge e) := by
  apply J.tape_on st σ h (physicalPort (Edge.map R.embedding e),J.edge e)
  apply List.mem_map.mpr
  let a : {e : Edge (S.free+S.fixed) // e∈S.graph.edges} := ⟨e,he⟩
  refine ⟨(actualEdgeTag (beforeActivation S) J.order a J.incident,J.edge e),
    List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_attach ..,rfl⟩),?_⟩
  let R' : AtomRealization (beforeActivation S) :=
    ⟨R.embedding,R.attends,fun _ => rfl,fun _ _ => rfl⟩
  have r : tupleRealization (beforeActivation S) R.tuple=some R' := R'.recovered_by_tuple
  simp only [actualEdgeTag,r]
  rfl

theorem tuple_word {X : Trace v} (len : X.length=S.free)
    {R : AtomRealization S} (q : tupleRealization S X=some R) : R.tuple=X := by
  apply List.ext_getElem (R.tuple_length.trans len.symm)
  intro i hi hi'
  unfold AtomRealization.tuple at hi ⊢
  simp only [List.getElem_ofFn]
  let a : Fin S.free := ⟨i,len ▸ hi'⟩
  exact (congrFun (tuple_realization_embedding len q) (Fin.castAdd S.fixed a)).trans
    (tuple_placement_on_slot S X len a)

/-- Loss to the actual post-exposure masks, on the very same words
and coin tape as the public forecast. This is not silently counted as
part of the deterministic pre-exposure rejection. -/
noncomputable def erased : Rat :=
  ((labelTuples v S.free).map fun X =>
    if (tupleRealization S X).isSome then 0 else J.realWeight st σ X).sum

private theorem actual_words (L : List (Trace v)) (len : ∀ X∈L,X.length=S.free) :
    (L.map (J.realWeight st σ)).sum =
      ((L.filterMap (tupleRealization S)).map
        (fun R => J.realWeight st σ R.tuple)).sum +
      (L.map (fun X => if (tupleRealization S X).isSome then 0 else J.realWeight st σ X)).sum := by
  induction L with
  | nil => exact (Rat.add_zero _).symm
  | cons X L ih =>
    have tail := ih (fun Y hy => len Y (List.mem_cons_of_mem X hy))
    cases eq : tupleRealization S X with
    | none =>
      simp only [List.filterMap_cons,eq,List.map_cons,List.sum_cons,Option.isSome_none,
        Bool.false_eq_true,ite_false]
      rw [tail]; grind
    | some R =>
      have hit := tuple_word (len X (List.mem_cons_self ..)) eq
      simp only [List.filterMap_cons,eq,List.map_cons,List.sum_cons,Option.isSome_some,
        ite_true,hit,Rat.zero_add]
      rw [tail,Rat.add_assoc]

theorem paid_plus_erased :
    scoreOf (J.forecast.colorRows P.stock st) σ =
      ((allAtomRealizations S).map (fun R => J.realWeight st σ R.tuple)).sum + J.erased st σ := by
  rw [AtomTupleForecast.colorRows,AtomTupleForecast.realized_score_mass]
  exact J.actual_words st σ (labelTuples v S.free) (fun _ h => label_tuple_length h)

end BulkMenu

namespace BulkMenu

/-- Erasing the operational masks again is idempotent. In particular
the provisional and the final menu use the same probability law. -/
def provisional (J : BulkMenu S P) : BulkMenu (beforeActivation S) P where
  order := J.order
  positive := J.positive
  incident := J.incident
  slot := J.slot
  edge := J.edge
  mask := J.mask
  ideal := J.ideal
  rate := J.rate
  rate0 := J.rate0
  room := J.room

/-- In the disjoint-color version of the exposure, the provisional
and operational positive tables agree exactly. No independence is
required of the ledger that imposed the extra masks. -/
theorem no_erasure (J : BulkMenu S P)
    (slots : ∀ x y,P.color st σ (guestSlotPort S.guest y)=some (J.slot x)→S.slotOK y=true)
    (edges : ∀ i∈S.graph.edges,∀ e,P.color st σ (physicalPort e)=some (J.edge i)→S.edgeOK e=true) :
    J.erased st σ=0 := by
  let L := labelTuples v S.free
  have z : (L.map (fun _ => (0:Rat))).sum=0 := by rw [rat_sum_const,Rat.mul_zero]
  refine Eq.trans ?_ z
  apply congrArg List.sum
  apply List.map_congr_left
  intro X hx
  by_cases h : 0<J.realWeight st σ X
  · have ok := ((J.realized_eq st σ X).resolve_left (Rat.ne_of_gt h)).2.1
    have seen : (tupleRealization (beforeActivation S) X).isSome=true := by
      simp only [legal,provisionalLegal,Bool.and_eq_true] at ok
      exact ok.1
    obtain ⟨r,q⟩ := Option.isSome_iff_exists.mp seen
    have w : r.tuple=X := tuple_word (S := beforeActivation S) (label_tuple_length hx) q
    have rr : 0<J.provisional.realWeight st σ r.tuple := by rw [w]; exact h
    let r' : AtomRealization S := {
      embedding := r.embedding
      attends := r.attends
      slotsAllowed := fun i => slots i (r.atFree i) (J.provisional.tape_slot st σ r rr i)
      edgesAllowed := fun i hi =>
        edges i hi (Edge.map r.embedding i) (J.provisional.tape_edge st σ r rr i hi) }
    have recov : tupleRealization S X=some r' := by
      rw [←w]
      exact r'.recovered_by_tuple
    rw [recov,Option.isSome_some,ite_eq_left rfl]
  · have n := (J.realWeight_bounds st σ X).1
    have e : J.realWeight st σ X=0 := by grind
    simp only [e,ite_self]

end BulkMenu

/-- All jobs in a color class share the protection, pin and mask tape. -/
structure BulkProgram (F : Fin j→AtomTemplate v g) (P : BulkPaint v g c) where
  menu : ∀ a,BulkMenu (F a) P

namespace BulkProgram
variable {F : Fin j→AtomTemplate v g} (A : BulkProgram F P)

noncomputable def weight (r : AtomChoice F) : Rat := (A.menu r.1).realWeight st σ r.2.tuple

noncomputable def live : List (AtomChoice F) :=
  (nativeAtomChoices F).filter (fun r => decide (0<A.weight st σ r))

noncomputable def val (f : Fin (A.live st σ).length) : Rat :=
  A.weight st σ (A.live st σ)[f.val]

theorem live_pos {r : AtomChoice F} (mem : r∈A.live st σ) : 0<A.weight st σ r :=
  of_decide_eq_true (List.mem_filter.mp mem).2

theorem live_nd : (A.live st σ).Nodup :=
  (native_atom_choices_nodup F).sublist List.filter_sublist

private theorem raw_of_list (T : List (AtomChoice F)) (w : AtomChoice F→Rat) (a : Fin j) :
    atomRawMass T a (fun e => w T[e.val]) =
      (T.map fun r => if a=r.1 then w r else 0).sum := by
  unfold atomRawMass jobCandidateIDs
  rw [sum_filter_as_ite]
  have h : (List.finRange T.length).map (fun i => T[i.val])=T := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have e := congrArg (List.map fun r : AtomChoice F => if a=r.1 then w r else 0) h
  rw [List.map_map] at e
  rw [←e]
  simp only [Function.comp_def,decide_eq_true_eq]

private theorem sum_at_job (w : AtomChoice F→Rat) (a : Fin j) :
    ((nativeAtomChoices F).map (fun r => if a=r.1 then w r else 0)).sum =
      ((allAtomRealizations (F a)).map (fun r => w ⟨a,r⟩)).sum := by
  rw [nativeAtomChoices,bulk_sum_flat]
  let V := fun b => ((allAtomRealizations (F b)).map (fun r => w ⟨b,r⟩)).sum
  have each (b : Fin j) :
      (((allAtomRealizations (F b)).map (Sigma.mk b)).map
        (fun r : AtomChoice F => if a=r.1 then w r else 0)).sum =
          if decide (b=a) then V b else 0 := by
    rw [List.map_map]
    by_cases h : b=a
    · subst b
      simp only [Function.comp_def,V,ite_true,decide_true]
    · have k : a≠b := Ne.symm h
      simp only [Function.comp_def,k,ite_false,decide_eq_true_eq,h,rat_sum_const,Rat.mul_zero]
  rw [List.map_congr_left (fun b _ => each b),←sum_filter_as_ite,List.filter_eq,
    (List.nodup_finRange _).count]
  simp [List.mem_finRange,Rat.add_zero,V]

theorem live_raw (a : Fin j) :
    atomRawMass (A.live st σ) a (A.val st σ) =
      ((allAtomRealizations (F a)).map (fun r => (A.menu a).realWeight st σ r.tuple)).sum := by
  rw [val_as_choice,raw_of_list,live,sum_filter_as_ite]
  refine Eq.trans ?_ (sum_at_job (A.weight st σ) a)
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  by_cases h : 0<A.weight st σ r
  · rw [ite_eq_left (decide_eq_true h)]
  · have k : 0≤A.weight st σ r := ((A.menu r.1).realWeight_bounds st σ r.2.tuple).1
    have z : A.weight st σ r=0 := by grind
    simp [z]
where
  val_as_choice : A.val st σ = fun e => A.weight st σ (A.live st σ)[e.val] := rfl

/-- A realization of the public color tests gives the raw stock,
subtracting precisely the losses to *later* ledger bans. -/
theorem stock (a : Fin j) {μ δ : Rat}
    (hit : Box (scoreOf ((A.menu a).forecast.colorRows P.stock st) σ -
      (A.menu a).predicted) δ)
    (slack : μ + (A.menu a).erased st σ + δ +
      ((A.menu a).rejects.length:Rat)*(A.menu a).ideal.cap ≤ 1) :
    μ≤atomRawMass (A.live st σ) a (A.val st σ) := by
  have score := (A.menu a).paid_plus_erased st σ
  have loss := (A.menu a).prediction_loss
  have low := hit.1
  rw [A.live_raw]
  grind

theorem points (D μ δ : Rat) (v0 : 0<v) (D0 : 0≤D) (μ0 : 0<μ)
    (rank : ∀ a,(F a).free≤K)
    (hit : ∀ a,Box (scoreOf ((A.menu a).forecast.colorRows P.stock st) σ -
      (A.menu a).predicted) δ)
    (slack : ∀ a, μ + (A.menu a).erased st σ + δ +
      ((A.menu a).rejects.length:Rat)*(A.menu a).ideal.cap ≤ 1)
    (cap : ∀ a,((v^(F a).free:Nat):Rat)*(A.menu a).range≤D) :
    BulkPoints (A.live st σ) (A.val st σ) K D μ := by
  refine ⟨v0,D0,μ0,A.live_nd st σ,?_,fun a => A.stock st σ a (hit a) (slack a),rank,?_⟩
  · intro f
    exact Rat.le_of_lt (A.live_pos st σ (List.getElem_mem _))
  · intro a f mem
    have e : a=(A.live st σ)[f.val].1 :=
      of_decide_eq_true (List.mem_filter.mp mem).2
    subst a
    let t := (A.live st σ)[f.val]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
      ((A.menu t.1).realWeight_bounds st σ t.2.tuple).2 Rat.natCast_nonneg) (cap t.1)

/-- These are true occupied-resource properties, not properties of zero
weight formal candidates that cannot be selected. -/
theorem slot_color (t : AtomChoice F) (mem : t∈A.live st σ) (s : Fin g×Fin v)
    (useS : s∈t.slots) :
    ∃ i,P.color st σ (guestSlotPort s.1 s.2)=some ((A.menu t.1).slot i) := by
  obtain ⟨y,memY,rfl⟩ := List.mem_map.mp useS
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp memY
  exact ⟨i,(A.menu t.1).tape_slot st σ t.2 (A.live_pos st σ mem) i⟩

theorem edge_color (t : AtomChoice F) (mem : t∈A.live st σ) (e : Edge v)
    (useE : e∈t.edges) :
    ∃ i,i∈(F t.1).graph.edges ∧ P.color st σ (physicalPort e)=some ((A.menu t.1).edge i) := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp useE
  exact ⟨i,mi,(A.menu t.1).tape_edge st σ t.2 (A.live_pos st σ mem) i mi⟩

end BulkProgram

variable {F : Fin j→AtomTemplate v g}

/-- No restriction on the number of ordinary colors. E.g. there can
be a special secondary-edge color besides main physical colors. -/
structure BulkPalette (A B : BulkProgram F P) where
  reserveSlot : Fin c
  reserveEdge : Fin c
  mainSlot : ∀ a x,(A.menu a).slot x≠reserveSlot
  mainEdge : ∀ a e,e∈(F a).graph.edges→(A.menu a).edge e≠reserveEdge
  backupSlot : ∀ a x,(B.menu a).slot x=reserveSlot
  backupEdge : ∀ a e,e∈(F a).graph.edges→(B.menu a).edge e=reserveEdge

noncomputable def BulkPalette.reserve {A B : BulkProgram F P} (C : BulkPalette A B)
    {L ν : Rat} (points : BulkPoints (B.live st σ) (B.val st σ) K L ν)
    (fixed : ∀ a,(F a).fixed≤2)
    (degree : ∀ t : AtomChoice F,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := F) t.1 then 2 else 0)) :
    BulkReserve (A.live st σ) (B.live st σ) K L ν where
  weight := B.val st σ
  nonnegative := points.nonnegative
  stock := points.stock
  point := points.point
  distinct := points.nd
  fixed := fixed
  incident := fun a => (B.menu a).incident
  degree := fun t _ => degree t
  edgeColor e := decide (P.color st σ (physicalPort e)≠some C.reserveEdge)
  slotColor s := decide (P.color st σ (guestSlotPort s.1 s.2)≠some C.reserveSlot)
  ordinaryEdge := by
    intro t mem e me
    obtain ⟨i,mi,q⟩ := A.edge_color st σ t mem e me
    exact decide_eq_true (fun h => C.mainEdge t.1 i mi (Option.some.inj (q.symm.trans h)))
  ordinarySlot := by
    intro t mem s ms
    obtain ⟨i,q⟩ := A.slot_color st σ t mem s ms
    exact decide_eq_true (fun h => C.mainSlot t.1 i (Option.some.inj (q.symm.trans h)))
  reserveEdge := by
    intro t mem e me
    obtain ⟨i,mi,q⟩ := B.edge_color st σ t mem e me
    rw [C.backupEdge t.1 i mi] at q
    simp [q]
  reserveSlot := by
    intro t mem s ms
    obtain ⟨i,q⟩ := B.slot_color st σ t mem s ms
    rw [C.backupSlot t.1 i] at q
    simp [q]

/-- The concrete scalar inputs at a sampled tape. These are per-job
estimates, prior to any matching or normalization. -/
structure RawCoupon (A : BulkProgram F P) (D μ δ : Rat) : Prop where
  cap : ∀ a,((v^(F a).free:Nat):Rat)*(A.menu a).range≤D
  hit : ∀ a, Box (scoreOf ((A.menu a).forecast.colorRows P.stock st) σ -
      (A.menu a).predicted) δ
  slack : ∀ a, μ + (A.menu a).erased st σ + δ +
      ((A.menu a).rejects.length:Rat)*(A.menu a).ideal.cap ≤ 1

/-- From the two literal tagged forecasts, the deterministic structural
bounds and the single normalized upper-pressure test, obtain a common
ordinary payment with the requested observables. Neither the set of
jobs left for reserve nor their realizations is an input. -/
theorem realize_live_tables (K t d : Nat) (D μ C L ν ε δ δ' : Rat)
    (A B : BulkProgram F P) (colors : BulkPalette A B)
    (ordinary : RawCoupon st σ A D μ δ) (backup : RawCoupon st σ B L ν δ')
    (D0 : 0≤D) (μ0 : 0<μ) (C1 : 1≤C) (L0 : 0≤L) (ν0 : 0<ν) (ε0 : 0<ε)
    (v0 : 0<v) (N : bulkMatchingCutoff K d D μ C L ν ε≤v)
    (cap : t*v.log2^3≤v) (guests : g≤2*v)
    (rank : ∀ a,(F a).free≤K) (fixed : ∀ a,(F a).fixed≤2)
    (attached : ∀ a,(F a).attached) (boundary : BulkBoundaryCap F t)
    (degree : ∀ t : AtomChoice F,∀ x,count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S := F) t.1 then 2 else 0))
    (pressure : ∀ x,rowStock (initial (atomChoiceHypergraph (A.live st σ))) x
      (normalizedAtomWeight (A.live st σ) (A.val st σ))≤1)
    (tests : List (BulkWatch F)) (meter : ∀ W∈tests,BulkMeter F C W) (many : tests.length≤v^d) :
    ∃ H : State (atomChoiceHypergraph (A.live st σ)),
    ∃ result : BulkReceipt (A.live st σ) (B.live st σ) H
      (PinColor.copiesAt v (bulkHostFraction K L ν C ε)),
    ∀ W∈tests, Box (W.cost result.paid.choices -
      W.mean (A.live st σ) (normalizedAtomWeight (A.live st σ) (A.val st σ))) (ε*(v:Rat)) := by
  have a := A.points st σ D μ δ v0 D0 μ0 rank ordinary.hit ordinary.slack ordinary.cap
  have b := B.points st σ L ν δ' v0 L0 ν0 rank backup.hit backup.slack backup.cap
  have h : BulkPressures (A.live st σ) (A.val st σ) K t D μ :=
    ⟨a,attached,fun i => (A.menu i).incident,fixed,pressure,guests,boundary⟩
  exact realize_bulk_tables K d D μ C L ν ε C1 L0 ν0 ε0 N cap h tests meter many
    (B.live st σ) (colors.reserve st σ b fixed degree)

end PinMerge
end BHPT.AtomPrep
