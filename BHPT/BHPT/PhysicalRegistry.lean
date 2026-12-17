module
public import BHPT.PhysicalSnapshot

@[expose] public section

/-! Predeclare the entire board and the actual short predecessor
registers together. The witness does not choose tags after sampling. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open PinMerge PinColor Coins Nibble FamilyAnchorState NativeAnchorRun BulkSnapshot Expansion Binary
variable {v g K n w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold v} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)

variable (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (k : Nat) (u : Fin v)
local notation "Board" => publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin
local notation "Shore" => T.nativeSnapshot t scale protect
local notation "Book" => J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap
local notation "Metric" => hubIncidence (rosterHome X.hub)
local notation "Chart" => (chartRate C.jointFloor)

noncomputable def pressureJobs :=
  catalogueOf (Board).jobs ++ (Shore).rate.registers Metric k u Book K α1

local notation "Registry" => T.pressureJobs t scale protect r D₀ b α α1 rate cap thin k u

theorem pressure_jobs_count (v5 : 5≤v) (guests : g≤2*v) (kh : K+1≤v)
    {h : Nat} (jobs : D.jobs.length≤v^h) :
    (Registry).length≤v^(h+6+(3*K+1))+v^(2+3*K+11) := by
  have v2 : 2≤v := by omega
  rw [pressureJobs,List.length_append]
  apply Nat.add_le_add (public_board_count T t scale protect X.scaffoldPalette r D₀ b α α1 rate
    cap thin h v2 jobs)
  apply (Shore).rate.registers_size Metric k u Book K α1 v2 guests v5 kh
  rw [J.book.writers_size,Nat.pow_two]
  have q := Nat.mul_le_mul_left v v2
  omega

theorem pressure_jobs_cap (N W : Nat) (tall : 5≤W) (atoms : 2*K+2≤W)
    (board : bulkCatalogueBound K α C.jointFloor≤N)
    (spokes : Chart^5*(α^3*Chart)≤(N:Rat)) (d : Nat) (bd : d≤r) (bk : d≤k) :
    ∀ T∈Registry,((v^T.free:Nat):Rat)*T.range≤(N:Rat) ∧ T.tags.length+1≤W ∧
      ∀ X∈labelTuples v T.free,T.legal X=true→(T.tagsAt X).Pairwise fun a b =>
        ¬PairWithin Metric d (atomPair (literalPort a.1)) (atomPair (literalPort b.1)) := by
  intro z mem
  rcases List.mem_append.mp mem with old | spoke
  · have e := catalogue_envelope (Board).jobs (Board).calibration C.joint_floor.1 (Board).probability old
    exact ⟨Rat.le_trans e.2 (Rat.natCast_le_natCast.mpr board),
      Nat.le_trans (Nat.succ_le_succ e.1) atoms,fun X m p =>
        ((Board).apart old X m p).imp (fun h t=>h (pair_widen bd t))⟩
  obtain ⟨_,sz,live⟩ := ((Shore).rate.registers_price Metric k u Book K α1 spoke).1
  exact ⟨(Shore).rate.registers_cap Metric k u Book K α1 spoke spokes,
    Nat.le_trans (Nat.succ_le_succ sz) tall, fun X m p=>
      (live X m p).imp (fun h t=>h (pair_widen bk t))⟩

theorem pressure_jobs_window {st : BulkStatus v g} {σ : BulkTape v g 5}
    {δ e ε μ : Rat} (δ0 : 0≤δ) (e0 : 0≤e) (eps : 0<ε) (m : 0<μ)
    (slack : μ+rowError K α C.jointFloor δ e+ε≤1)
    (sizes : ∃ A h n d,bulkTestCutoff K 5 A h α C.jointFloor ε≤v ∧
      BulkSizes v A h D₀ (b+2*(D₀+1)^r) r n d)
    (obs : ∀ a∈Registry,Box
      (scoreOf (a.colorRows (T.colors.stock t scale protect) st) σ-
        a.predictedTaggedMass B t (T.colors.stock t scale protect) (allNativePorts v g) (fun _=>1-C.ρ))
      (3*δ+((v^a.free:Nat):Rat)*(a.range*((a.tags.length:Rat)*e)))) :
    BulkWindow Board st σ δ e ε μ ∧
    (Shore).Heard Metric k u Book K α δ e st σ := by
  have pos : 0≤rowError K α C.jointFloor δ e := Rat.add_nonneg
    (Rat.mul_nonneg (by decide) δ0)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg e0))
  exact ⟨⟨sizes,fun a p=>obs a (List.mem_append_left _ p),e0,α1,eps,m,pos,slack⟩,
    (Shore).heard Metric k u Book K α1 e0 (fun a p=>obs a (List.mem_append_right _ p))⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
