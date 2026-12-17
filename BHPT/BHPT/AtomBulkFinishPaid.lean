module
public import BHPT.AtomBulkFinishLevels

@[expose] public section

/-! # Actual payment from enrolled ordinary and backup menus

The matching cap, read costs, normalization and all assignment
codegrees use *named* integer cutoffs. Neither a fractional matching
nor a backup table is an input. Apart from the original decomposition
and the old-pin sampling result, the outstanding constraints are the
two pressure inequalities on role and oriented-edge probabilities.
The same live choices pay every prescribed observation.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble

variable {v g c j K D b r t d n ℓ C h : Nat} {α ρ ε μ δ e M η : Rat}
  {P : BulkPaint v g c} {S : AtomTemplate v g} {ι : Type} {F : Fin j→AtomTemplate v g}
  {st : BulkStatus v g} {σ : BulkTape v g c}

/-- There are two earlier labels on a boundary, and at most two
direct predecessors of the primary. Jobs using fewer coordinates
can ignore the spare ones. Additional constant choices (e.g.
normal vs reserve) can be indexed by the outer finite list. -/
noncomputable def bulkStage (L : List ι) (plan : ι→Trace v→Option (MenuItem P)) :
    List (MenuItem P) :=
  L.flatMap (fun i => (labelTuples v 4).filterMap (plan i))

theorem bulk_stage_count (L : List ι) (plan : ι→Trace v→Option (MenuItem P))
    (n : L.length≤v^d) : (bulkStage L plan).length≤v^(d+4) := by
  rw [Nat.pow_add]
  refine Nat.le_trans (flatMap_length_bound L _ (v^4) ?_) (Nat.mul_le_mul_right _ n)
  intro i _
  exact Nat.le_trans (List.length_filterMap_le ..) (Nat.le_of_eq (label_tuple_count ..))

theorem bulk_enrolled (L : List ι) (plan : ι→Trace v→Option (MenuItem P))
    {J : BulkMenu S P} {i : ι} (m : i∈L) (X : Trace v)
    (len : X.length=4) (eq : plan i X=some J.item) :
    J.item∈bulkStage L plan :=
  List.mem_flatMap.mpr ⟨i,m,List.mem_filterMap.mpr ⟨X,len ▸ label_tuple_complete X,eq⟩⟩

theorem PublicBulk.count_stage (A : PublicBulk P K D b r α ρ)
    (L : List ι) (plan : ι→Trace v→Option (MenuItem P))
    (registered : A.jobs=bulkStage L plan) (jobs : L.length≤v^d) (v2 : 2≤v) :
    (catalogueOf A.jobs).length≤v^(d+4+(3*K+1)) :=
  A.count v2 (by rw [registered];exact bulk_stage_count L plan jobs)

def bulkPaidCutoff (K c d C h : Nat) (α ρ ε μ M η : Rat) : Nat :=
  let D := bulkPointConstant K (α^K) ρ
  max (bulkTestCutoff K c C h α ρ ε) (bulkMatchingCutoff K d D μ M D μ η)

namespace PublicBulk

variable {A : PublicBulk P K D b r α ρ}

theorem pay (N : bulkPaidCutoff K c d C h α ρ ε μ M η≤v)
    (z : BulkSizes v C h D b r n ℓ)
    (chosen : A.Sample st σ δ e) (e0 : 0≤e) (α1 : 1≤α)
    (ε0 : 0<ε) (μ0 : 0<μ) (M1 : 1≤M) (η0 : 0<η)
    (slack : μ+rowError K α ρ δ e+ε≤1)
    (U V : BulkProgram F P) (colors : BulkPalette U V)
    (main : ∀ a,A.Active st σ (U.menu a)) (aux : ∀ a,A.Active st σ (V.menu a))
    (cap : t*v.log2^3≤v) (guests : g≤2*v)
    (attached : ∀ a,(F a).attached) (boundary : BulkBoundaryCap F t)
    (degree : ∀ t : AtomChoice F,∀ x,Binary.count t.2.edges (fun e => backupTouches e x)≤
      (if x∈t.2.slots then K+1 else 0)+(if x∈backupFixed (S:=F) t.1 then 2 else 0))
    (slots : ∀ i y,((List.finRange j).map fun a =>
      (U.menu a).atSlot st σ i y).sum≤1)
    (physical : ∀ f,((List.finRange j).map fun a =>
      (U.menu a).atPhysical st σ f).sum≤1)
    (tests : List (BulkWatch F)) (meter : ∀ W∈tests,BulkMeter F M W) (many : tests.length≤v^d) :
    ∃ B : State (atomChoiceHypergraph (U.live st σ)),
    ∃ result : BulkReceipt (U.live st σ) (V.live st σ) B
      (PinColor.copiesAt v (bulkHostFraction K (bulkPointConstant K (α^K) ρ) μ M η)),
    ∀ W∈tests, Box (W.cost result.paid.choices -
      W.mean (U.live st σ) (U.normalized st σ)) (η*(v:Rat)) := by
  have tg : bulkTestCutoff K c C h α ρ ε≤v := Nat.le_trans (Nat.le_max_left ..) N
  let L := bulkPointConstant K (α^K) ρ
  have order : bulkMatchingCutoff K d L μ M L μ η≤v := Nat.le_trans (Nat.le_max_right ..) N
  obtain ⟨large,_,room⟩ := bulk_test_size tg z
  have a := coupon chosen e0 U main ε0 room slack
  have b := coupon chosen e0 V aux ε0 room slack
  have cap0 : 0≤L := by
    unfold L bulkPointConstant
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.pow_nonneg (by grind))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos A.positive)))
  have norm : ∀ i,0<(U.menu i).stock st σ := by
    intro i
    have lower := stock_floor chosen e0 (main i) ε0 room slack
    grind
  exact realize_live_tables st σ K t d L μ M L μ η _ _ U V colors a b cap0 μ0 M1 cap0 μ0 η0
    (by omega) order cap guests (fun i => (bounds (main i).1).1.rank)
    (fun i => (bounds (main i).1).2) attached boundary degree
    (U.capacity st σ norm slots physical) tests meter many

/-- The exceptional-role point estimate includes inadmissible
prescriptions. Its constant has no exponent growing with rank K. -/
theorem point (N : bulkTestCutoff K c C h α ρ ε≤v)
    (z : BulkSizes v C h D b r n ℓ)
    (chosen : A.Sample st σ δ e) (e0 : 0≤e) (α1 : 1≤α)
    (ε0 : 0<ε) (μ0 : 0<μ) (δ0 : 0≤rowError K α ρ δ e)
    (slack : μ+rowError K α ρ δ e+ε≤1)
    (J : BulkMenu S P) (m : A.Active st σ J)
    {p : Rat} (p0 : 0≤p) (rate : (v:Rat)*p≤α)
    (R : List (RevealStep v p)) (len : R.length=S.free) (law : J.ideal.mass=BulkPrior.point R)
    (H : BulkPattern v) (full : H.length=S.free) (few : (BulkPattern.pins H).length≤3) :
    (v:Rat)^(BulkPattern.pins H).length*J.probability st σ H ≤
      (α^3/(ρ^36)+rowError K α ρ δ e)/μ := by
  by_cases hit : ∃ q : BulkSlice J,q.shape=H
  · obtain ⟨q,rfl⟩ := hit
    obtain ⟨cal,bound⟩ := bounds m.1
    have t := (read_raw chosen e0 m.1).2 q few
    exact q.absolute_probability st σ few bound δ0 t (q.prior_bound few p0 α1 rate R len law)
      A.positive A.probability cal.floor m.2
      (stock_floor chosen e0 m ε0 (bulk_test_size N z).2.2 slack) μ0
  · have a0 : 0≤α := by grind
    have w := Rat.mul_nonneg (Rat.pow_nonneg (n:=3) a0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n:=36) A.positive)))
    rw [J.unsupported m.2 H full (fun q eq => hit ⟨q,eq⟩),Rat.mul_zero,
      Rat.div_def,Rat.div_def]
    exact Rat.mul_nonneg (Rat.add_nonneg w δ0) (Rat.le_of_lt (Rat.inv_pos.mpr μ0))

end PublicBulk
end BHPT.AtomPrep.PinMerge
