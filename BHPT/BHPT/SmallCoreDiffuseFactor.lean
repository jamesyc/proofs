module
public import BHPT.SmallCoreDiffusePaidStock
public import BHPT.SmallCoreSampleLayerIDs

@[expose] public section

/-! Diffuse block reserve of original leaf IDs. After internal payment,
the only *placement* estimate still needed by this implication is the
accuracy of the combined sample and post-sample good bills. The block
parameters pay for the original edge count, the owner and bad fees and
all deleted tickets on each side. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology Internal SampleFactorial.Tickets
variable {F : Family b} {ρ : Rat} {C : Prepared F (exactMean F) ρ} {T R : Nat}
variable (A : Plan C 21 T R) (ip : (i : Fin b)→Fin (F i).order→Fin 21)
variable {Qs Qp : SampleFactorial.PoolLayout b 21} {m : Mode b}
  {X E : Ledger F 3} {st pt : List (Fin b)}

private theorem band_from_tally {L O W H t e a y : Rat} (large : t-e≤L ∧ L≤t+e)
    (o : 0≤O) (w : 0≤W) (guard : O+W≤a) (eq : H=L+O+W) (cap : e+a≤y) :
    t-y≤H ∧ H≤t+y := by
  constructor <;> grind

theorem initial_band (h : FullCore E.block)
    (sample : Trace Qs m (⟨C.initial,fun _ _ => 0⟩ : Ledger F 3) A.tasks st X)
    (post : Trace Qp m (A.carriedLedger ip X) (A.postTasks ip) pt E)
    (t0 : 0≤exactMean F) (ρ0 : 0≤ρ)
    (upper : ∀ i,((F i).size:Rat)≤(101:Rat)/100*exactMean F)
    (core : ∀ i,(F i).coreCount≤T)
    (tip : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤2*ρ*exactMean F)
    (initialBad : SampleLocalCaps (F:=F) (ρ:=ρ) (T:=T) (R:=R) (A.carriedLedger ip X).usage)
    (b2 : 2≤b) (n : Nat) (w0 : 0<ρ*(n:Rat)) (k : Int) (classify : ∀ i,sizeClass F ρ n i=k)
    (δ e : Rat) (width : ρ*(n:Rat)+(T:Rat)+(b:Rat)≤δ*exactMean F)
    (capacity : e+adverse ρ (exactMean F) R+(b:Rat)≤δ*exactMean F)
    (bills : ∀ x,exactMean F-e≤A.largeBills ip X E x ∧ A.largeBills ip X E x≤exactMean F+e) :
    (MultiLeaf.copies h.frames).DegreeBand (exactMean F) (δ*exactMean F-(b:Rat)) := by
  constructor
  · intro i
    have raw := h.guest_band n T ρ (by omega) w0 k classify core i
    constructor <;> grind
  · intro x
    exact band_from_tally (bills x) Rat.natCast_nonneg Rat.natCast_nonneg
      (A.owner_bad_charge ip h post t0 ρ0 upper core tip initialBad x)
      (A.host_degree_bill ip h sample post x) (by grind)

theorem InternalPaid.factor {h : FullCore E.block} {paid : List (Copy h.frames × Fin b)}
    (pay : A.InternalPaid h paid) (b2 : 2≤b) (δ : Rat) (t0 : 0≤exactMean F)
    (δ0 : 0≤δ) (slack : 125*δ≤sampleAlpha)
    (before : (MultiLeaf.copies h.frames).DegreeBand (exactMean F) (δ*exactMean F-(b:Rat))) :
    (residualGraph h.frames (paid.map Prod.fst)).DegreeBand (exactMean F) (δ*exactMean F) ∧
    Nonempty ((residualGraph h.frames (paid.map Prod.fst)).Reserve (reserveSize (exactMean F))) := by
  have band := Original.residual_degree_band h.frames h.openGraph pay.serial _ _ before
  rw [Rat.sub_add_cancel] at band
  refine ⟨band,?_⟩
  exact (residualGraph h.frames (paid.map Prod.fst)).paper_reserve b2 (exactMean F) δ
    ((1:Rat)/5*sampleAlpha) ((13:Rat)/20) (20*δ) (reserveSize (exactMean F))
    t0 (by decide +kernel) δ0 (by decide +kernel) (Rat.mul_nonneg (by decide +kernel) δ0)
    (reserve_size_lower _ t0) (by grind) (by grind) band pay.expansion

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
