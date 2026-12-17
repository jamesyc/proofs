module
public import BHPT.AtomBulkFinishGeometry
public import BHPT.AtomBulkFinishSumRoles

@[expose] public section

/-! # Registration and reuse of post-activation jobs

A public test sees the guest, the local tree, colors, fixed labels,
prior and geometric exclusions. Its identity does not depend on
the operational address permissions. In particular the permission
map may itself be read off the realized tape *after* the catalogue
is formed. Both calibrated occupations and actual raw stock bounds
below come from that same catalogue, for all registered jobs at once.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern

variable {v g c j K d n b r D : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {J : BulkMenu S P} {F : Fin j→AtomTemplate v g} {α ρ ε μ δ e : Rat}

def BulkMenu.item (J : BulkMenu S P) : MenuItem P :=
  ⟨beforeActivation S,J.provisional⟩

def BulkSlice.preactivate (C : BulkSlice J) : BulkSlice J.provisional :=
  ⟨C.shape,C.full,C.witness,C.size,C.legal⟩

theorem BulkSlice.preactivate_forecast (C : BulkSlice J) (p : 0<holes C.shape) :
    C.preactivate.forecast p=C.forecast p := rfl

/-- If no admissible geometric extension exists the actual price is
zero on *any* admitted tape, even without a concentration theorem. -/
theorem BulkMenu.unsupported (J : BulkMenu S P) {st : BulkStatus v g} {σ : BulkTape v g c}
    (a : J.Admitted st σ) (H : BulkPattern v) (len : H.length=S.free)
    (bad : ∀ C : BulkSlice J,C.shape≠H) : J.probability st σ H=0 := by
  have z := sum_plug H (J.realWeight st σ)
  rw [len] at z
  have absent : ∀ X∈labelTuples v (holes H),J.realWeight st σ (plug H X)=0 := by
    intro X m
    rcases J.realized_eq st σ (plug H X) with e|⟨_,ok,_⟩
    · exact e
    · exact False.elim (bad ⟨H,len,X,label_tuple_length m,ok⟩ rfl)
  have p : ((labelTuples v (holes H)).map (fun X => J.realWeight st σ (plug H X))).sum=0 := by
    rw [List.map_congr_left absent,rat_sum_const,Rat.mul_zero]
  unfold probability withPattern
  rw [J.admitted_sum st σ a (fun X => indicator (fits H X)),←z,p,
    Rat.div_def,Rat.zero_mul]

theorem extend_clear (f : BulkForbid v) (k : Nat)
    (cap : ∀ X : Trace v,X.length<k→(f X).length<v) :
    ∃ X : Trace v,X.length=k ∧ bulkClear f X=true := by
  induction k with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    obtain ⟨X,len,pass⟩ := ih (fun X m => cap X (Nat.lt_succ_of_lt m))
    have outside : ∃ x,x∉f X := by
      apply Classical.byContradiction
      intro l
      have sub : List.finRange v⊆f X := fun x _ => Classical.byContradiction
        (fun no => l ⟨x,no⟩)
      have h := (List.nodup_finRange v).length_le_of_subset sub
      rw [List.length_finRange] at h
      exact Nat.not_le_of_lt (cap X (by omega)) h
    obtain ⟨x,e⟩ := outside
    refine ⟨x::X,congrArg Nat.succ len,?_⟩
    rw [bulkClear,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨e,pass⟩

theorem BulkMenu.Static.possible {W : BulkBlock v} (h : J.Static W)
    (size : ∀ Z : Trace v,Z.length<S.free→(W.extra Z).length<v)
    (H : BulkPattern v) (len : H.length=S.free) :
    (∃ C : BulkSlice J,C.shape=H) ↔ W.pass (pins H)=true := by
  constructor
  · rintro ⟨C,rfl⟩
    exact h.pinned C
  intro good
  have cap : ∀ X : Trace v,X.length<holes H→(W.bound (pins H) X).length<v := by
    intro X lt
    apply size
    have k := sizes H
    rw [List.length_append]
    omega
  obtain ⟨X,n,t⟩ := extend_clear _ _ cap
  refine ⟨⟨H,len,X,n,(h.pass_iff ((plug_length H n).trans len)).mpr ?_⟩,rfl⟩
  exact W.exchange (plug_perm H n).symm (W.append_ok good t)

structure PublicBulk (P : BulkPaint v g c) (K D b r : Nat) (α ρ : Rat) where
  jobs : List (MenuItem P)
  roster : List (HubPlacement v g)
  sparse : MenuItem P → SparsePalette v g
  cap : ∀ a,(rosterIncidence roster a).length≤D
  thin : ∀ t∈jobs,∀ a,((sparse t).forbidden a).length≤b
  separated : ∀ t∈jobs,spread (rosterHome roster) r (bulkBase t.1)
  mask : ∀ t∈jobs,t.2.Static (((sparse t).ground roster r).exclusions t.1)
  calibration : ∀ t∈jobs,t.2.Calibrated K α ρ
  boundary : ∀ t∈jobs,t.1.fixed≤2
  positive : 0<ρ
  probability : ρ≤1

namespace PublicBulk

variable (A : PublicBulk P K D b r α ρ)

theorem count (v2 : 2≤v) (amount : A.jobs.length≤v^d) :
    (catalogueOf A.jobs).length≤v^(d+(3*K+1)) :=
  catalogue_length _ v2 amount fun t z => (A.calibration t z).rank

theorem apart {T : AtomTupleForecast v g c} (z : T∈catalogueOf A.jobs)
    (X : Trace v) (hx : X∈labelTuples v T.free) (ok : T.legal X=true) :
    (T.tagsAt X).Pairwise (fun a b => ¬PairWithin (hubIncidence (rosterHome A.roster)) r
      (atomPair (literalPort a.1)) (atomPair (literalPort b.1))) :=
  catalogue_separated A.jobs
    (fun t h => ((A.sparse t).ground A.roster r).far (A.separated t h) (A.mask t h))
    z X hx ok

/-- Keep the *actual* exponent and budgets in the joint row bound. -/
def Sample (st : BulkStatus v g) (σ : BulkTape v g c) (δ e : Rat) : Prop :=
  ∀ T∈catalogueOf A.jobs,
    Box (scoreOf (T.colorRows P.stock st) σ-
      T.predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate)
        (3*δ+((v^T.free:Nat):Rat)*(T.range*((T.tags.length:Rat)*e)))

def Active (st : BulkStatus v g) (σ : BulkTape v g c) (J : BulkMenu S P) : Prop :=
  J.item∈A.jobs ∧ J.Admitted st σ

variable {st : BulkStatus v g} {σ : BulkTape v g c}
variable {A}

theorem read_raw (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (m : J.item∈A.jobs) :
    Box (scoreOf (J.forecast.colorRows P.stock st) σ-J.predicted) (rowError K α ρ δ e) ∧
      ∀ C : BulkSlice J,(pins C.shape).length≤3→C.sampled st σ (rowError K α ρ δ e) := by
  obtain ⟨h,k⟩ := catalogue_outcome _ A.calibration A.positive A.probability e0 st σ chosen
    J.provisional m
  refine ⟨h,fun C few p => ?_⟩
  have t := k C.preactivate few p
  rwa [C.preactivate_forecast p] at t

theorem mask_live (m : J.item∈A.jobs) :
    J.Static (((A.sparse J.item).ground A.roster r).exclusions S) := by
  have u := A.mask _ m
  exact ⟨u.mask,u.inside,u.injective⟩

theorem bounds (m : J.item∈A.jobs) :
    J.Calibrated K α ρ ∧ S.fixed≤2 := by
  have u := A.calibration _ m
  exact ⟨⟨u.rank,u.prior,u.floor⟩,A.boundary _ m⟩

theorem transfer (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (active : A.Active st σ J)
    (ε0 : 0<ε)
    (room : bulkFenceMultiplier K (α^K) ε*
      (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v) :
    Box (J.stock st σ-1) (rowError K α ρ δ e+ε) ∧
      (J.rejects.length:Rat)*J.ideal.cap≤ε ∧
      ∀ C : BulkSlice J,(pins C.shape).length≤3→
        C.sampled st σ (rowError K α ρ δ e) ∧ C.uncut-C.ideal≤ε := by
  obtain ⟨f,p⟩ := read_raw chosen e0 active.1
  have h := mask_live active.1
  obtain ⟨cal,fix⟩ := bounds active.1
  obtain ⟨u,w⟩ := (A.sparse J.item).width A.roster r A.cap (A.thin _ active.1) fix
  let W := ((A.sparse J.item).ground A.roster r).exclusions S
  let q := (D+1)^r+b
  have short : ∀ X : Trace v,X.length<S.free→(W.extra X).length≤3*q+K*q :=
    fun _ len => W.width u w (Nat.lt_of_lt_of_le len cal.rank)
  have count := J.mask_count W.extra h.injective short (fun X _ => h.full_pass X)
  have budget := Nat.le_trans (Nat.mul_le_mul_left (bulkFenceMultiplier K (α^K) ε)
    (Nat.add_le_add_right (Nat.add_le_add cal.rank fix) (3*q+K*q))) room
  have loss := bulk_fence_scaled _ _ J.ideal.cap J.order ε0 J.ideal.cap0 J.positive
    cal.rank count cal.prior budget
  refine ⟨J.stock_control st σ active.2 f loss,loss,fun C few => ⟨p C few,?_⟩⟩
  exact h.slice_loss C u w _ _ ε0 cal.rank cal.prior (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ (K+2))) room)

theorem stock_floor (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (active : A.Active st σ J) (ε0 : 0<ε)
    (room : bulkFenceMultiplier K (α^K) ε*
      (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v)
    (slack : μ+rowError K α ρ δ e+ε≤1) :
    μ≤J.stock st σ := by
  have lo := (transfer chosen e0 active ε0 room).1.1
  grind

theorem prescription (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (active : A.Active st σ J) (ε0 : 0<ε) (μ0 : 0<μ)
    (room : bulkFenceMultiplier K (α^K) ε*
      (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v)
    (slack : μ+rowError K α ρ δ e+ε≤1)
    (δ0 : 0≤rowError K α ρ δ e)
    (C : BulkSlice J) (few : (pins C.shape).length≤3)
    {p : Rat} (p0 : 0≤p) (α1 : 1≤α) (rate : (v:Rat)*p≤α)
    (R : List (RevealStep v p)) (len : R.length=S.free) (law : J.ideal.mass=BulkPrior.point R) :
    let z := rowError K α ρ δ e
    Box (C.scale*J.probability st σ C.shape-C.ratio st σ*C.uncut)
      ((z+(ρ^36)⁻¹*ε+(α^3/(ρ^36))*(z+ε))/μ) := by
  obtain ⟨stock,_,h⟩ := transfer chosen e0 active ε0 room
  obtain ⟨hit,lost⟩ := h C few
  obtain ⟨cal,bound⟩ := bounds active.1
  exact C.conditional st σ few bound δ0 hit (C.prior_bound few p0 α1 rate R len law)
    A.positive A.probability cal.floor lost active.2
    (stock_floor chosen e0 active ε0 room slack) μ0 stock

theorem coupon (chosen : A.Sample st σ δ e) (e0 : 0≤e)
    (B : BulkProgram F P) (active : ∀ a,A.Active st σ (B.menu a))
    (ε0 : 0<ε)
    (room : bulkFenceMultiplier K (α^K) ε*
      (K+2+(3*((D+1)^r+b)+K*((D+1)^r+b)))≤v)
    (slack : μ+rowError K α ρ δ e+ε≤1) :
    RawCoupon st σ B (bulkPointConstant K (α^K) ρ) μ (rowError K α ρ δ e) := by
  refine ⟨fun a => ?_,fun a => (read_raw chosen e0 (active a).1).1,fun a => ?_⟩
  · have cal := (bounds (active a).1).1
    exact (B.menu a).cut_cap _ _ cal.rank cal.prior A.positive A.probability cal.floor
  · have h := (active a).2
    rw [(B.menu a).no_erasure st σ h.slots h.edges,Rat.add_zero]
    exact Rat.le_trans (Rat.add_le_add_left.mpr
      (transfer chosen e0 (active a) ε0 room).2.1) slack

end PublicBulk
end BHPT.AtomPrep.PinMerge
