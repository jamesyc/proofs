module
public import BHPT.PhysicalColumnRoster

@[expose] public section

/-! Both registered rosters are extracted from one draw. The explicit
observation constructor also admits marked-terminal readers sharing
that draw, without assuming independence after selection. -/
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion
variable {v g K w l n : Nat} {F : Family g}
    (S : Stage F K w l v) (crop : S.Crops) (X : S.uncut.Scaffold v)
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {B : NativeBank v g} {C : SColorScale} (T : TipBook.Tape J B C)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (r D₀ b : Nat) (α : Rat) (α1 : 1≤α) (rate : (v:Rat)*J.seat.p≤α)
    (cap : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤b)
    (offer : BulkHubOffer (T.colors.bulkPaint t scale protect) X.hub)

    {L L' : Fin g→Nat} {exp : Nat} {z C₀ : Rat}
    (cost : (S.result crop).Costed w v L) (ready : S.uncut.Ready L' w v exp z C₀)
    (fit : Fits n F) (Q : Nat) (low : ∀ h∈X.hub,v≤Q*h.pins)
    (tag : Fin 5) (small : C.jointFloor≤1)

open TerminalMoments
variable (k : Nat) (u : Fin v) (d : Nat) (δ e ε μ : Rat)

local notation "Stock" => (T.colors.bulkPaint t scale protect)
local notation "Snap" => (T.nativeSnapshot t scale protect)
local notation "Chart" => (TipBook.Tape.chartRate C.jointFloor)
local notation "Board" => publicBoard T t scale protect X.scaffoldPalette r D₀ b α α1 rate cap thin
local notation "Sheet" => T.pressureJobs t scale protect r D₀ b α α1 rate cap thin k u
local notation "Billed" => S.pressureColumns crop X T t scale protect r D₀ α α1 rate cap offer
  cost ready fit Q low tag small
local notation "Pins" => nativePinColumns T t scale protect r D₀ b α α1 rate cap thin offer
local notation "Book" => J.book.writers J.v0 J.b0 J.b1 J.m1 J.k0 J.gap
local notation "Metric" => hubIncidence (rosterHome X.hub)

structure PressureReceipt (M : BulkSelection offer) : Prop where
  depth : M.d=d
  excess : M.ζ=C.ζ
  skeleton : M.old=T.old
  occupation : M.sk=T.sk
  marked : M.Z=J.book.pin.exceptional
  radius : M.radius=T.radius
  legal : M.k∈outcomes (allNativePorts v g)
  merge : M.ω∈outcomes (planAddresses (B.prepared t M.k).colored.length t)
  paint : M.σ∈outcomes (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g))
  window : BulkWindow Board (BulkGauge.state Stock M.d M.k M.ω) M.σ δ e ε μ
  heard : (Snap).Heard Metric k u Book K α δ e (BulkGauge.state Stock M.d M.k M.ω) M.σ
  columns : ∀ q∈Billed,q.Read Stock M.d M.k M.ω M.σ δ e
  pins : ∀ q∈Pins,q.Read Stock M.d M.k M.ω M.σ δ e
  incoming : ∀ x,(offer.incomingColumn D₀ cap tag x).Read Stock M.d M.k M.ω M.σ δ e
  printed : ∀ y,C.leaf*anchorSum (T.colors.ideal y)-TerminalDegreeProbe.fee C v δ e≤
    ((rawTerminalGraph Stock (BulkGauge.state Stock M.d M.k M.ω) M.σ 1).degree y:Rat)

local notation "Receipt" => S.PressureReceipt crop X T t scale protect r D₀ b α α1 rate cap thin offer
  cost ready fit Q low tag small k u d δ e ε μ

variable (Y : List (BulkColumn v g 5))
  (δ0 : 0<δ) (e0 : 0≤e) (eps : 0<ε) (m : 0<μ)
  (slack : μ+rowError K α C.jointFloor δ e+ε≤1)
  (sizes : ∃ A h n d,bulkTestCutoff K 5 A h α C.jointFloor ε≤v ∧
      BulkSizes v A h D₀ (b+2*(D₀+1)^r) r n d)

include δ0 e0 eps m slack sizes in
theorem pressure_extract (M : BulkSelection offer)
    (depth : M.d=d) (excess : M.ζ=C.ζ)
    (old : M.old=T.old) (occ : M.sk=T.sk) (mark : M.Z=J.book.pin.exceptional)
    (radius : M.radius=T.radius) (legal : M.k∈outcomes (allNativePorts v g))
    (merge : M.ω∈outcomes (planAddresses (B.prepared t M.k).colored.length t))
    (paint : M.σ∈outcomes (colorTapeAddresses (T.colors.stock t scale protect) (allNativePorts v g)))
    (obs : ∀ a∈Sheet,Box
      (scoreOf (a.colorRows (T.colors.stock t scale protect) (BulkGauge.state Stock M.d M.k M.ω)) M.σ-
        a.predictedTaggedMass B t (T.colors.stock t scale protect) (allNativePorts v g) (fun _=>1-C.ρ))
      (3*δ+((v^a.free:Nat):Rat)*(a.range*((a.tags.length:Rat)*e))))
    (cols : ∀ q∈(Y++Billed)++Pins,q.Read Stock M.d M.k M.ω M.σ δ e)
    (incoming : ∀ x,(offer.incomingColumn D₀ cap tag x).Read Stock M.d M.k M.ω M.σ δ e)
    (printed : ∀ y,C.leaf*anchorSum (T.colors.ideal y)-TerminalDegreeProbe.fee C v δ e≤
      ((rawTerminalGraph Stock (BulkGauge.state Stock M.d M.k M.ω) M.σ 1).degree y:Rat)) :
    Receipt M ∧ ∀ q∈Y,q.Read Stock M.d M.k M.ω M.σ δ e := by
  obtain ⟨win,heard⟩ := T.pressure_jobs_window t scale protect r D₀ b α α1 rate cap thin k u
    (st:=BulkGauge.state Stock M.d M.k M.ω) (σ:=M.σ) (Rat.le_of_lt δ0) e0 eps m slack sizes obs
  exact ⟨⟨depth,excess,old,occ,mark,radius,legal,merge,paint,win,heard,
     fun q h=>cols q (List.mem_append_left _ (List.mem_append_right _ h)),
     fun q h=>cols q (List.mem_append_right _ h),incoming,printed⟩,
     fun q h=>cols q (List.mem_append_left _ (List.mem_append_left _ h))⟩

variable (h G j N j₀ : Nat)

local notation "sep" => (4*(t*(d+1))+2)
local notation "width" => (2^(G*(v.log2.log2+1)^j):Nat)

/-- Numerical cost of the two rosters. The optional columns enter only
through their genuine number and pre-draw calibration/separation. -/
structure PressureBudget (h₀ : Nat) : Prop where
  v5 : 5≤v
  kh : K+1≤v
  jobs : (S.result crop).jobs.length≤v^h₀
  count : (v^(h₀+6+(3*K+1))+v^(2+3*K+11))+X.hub.length+
    ((Y.length+(v+(v+(v^2+(Edge.capacity v*8+v*X.hub.length)))))+v^(j₀+(1+(1+(1+(2*K+(2+K)))))))+
    2*v≤v^h
  rad : sep≤r
  root : sep≤k
  far : sep+sep≤X.bound.radius
  board : bulkCatalogueBound K α C.jointFloor≤N
  spokes : Chart^5*(α^3*Chart)≤(N:Rat)
  degree : 2*(D₀+1)*Q≤N
  interior : 4*((v:Rat)*J.seat.p)^2*C.jointFloor⁻¹*C.jointFloor⁻¹≤(N:Rat)
  bc : 2*(2*J.M*(Chart+C.jointFloor⁻¹)^2)≤(N:Rat)
  bo : ((2*(D₀+1):Nat):Rat)*(α*(Q:Rat)*C.jointFloor⁻¹) ≤(N:Rat)
  bg : ((2*X.gateWidth:Nat):Rat)*(24*Scaffold.gateCost Chart α C.jointFloor)≤(N:Rat)
  bl : (Q:Rat)*C.jointFloor⁻¹≤(N:Rat)
  wo : D₀+3≤width
  wg : X.gateWidth+1≤width
  paid : ∀ q∈Y,X.admissibleTest sep N width q
  stars : 6≤width
  con : 2*K+2≤width
  quota : Q+1≤width
  time : t≤G*(v.log2.log2+1)^j
  depth : d+1≤G*(v.log2.log2+1)^j
  amount : N≤width

variable {h₀ : Nat} (A : S.PressureBudget crop X (J:=J) (C:=C) t r D₀ α Q k d Y h G j N j₀ h₀)

local notation "Charged" => (Y++Billed)

include A in
theorem pressure_enroll :
    (Sheet).length+X.hub.length+
      ((Charged).length+v^(j₀+(1+(1+(1+(2*K+(2+K)))))))+2*v≤v^h ∧
    (∀ a∈Sheet,((v^a.free:Nat):Rat)*a.range≤(N:Rat)) ∧
    (∀ q∈Charged,q.Calibrated N) ∧ (∀ q∈Charged,q.Far (rosterHome X.hub) sep) ∧
    (6≤width ∧ D₀+1≤width ∧ Q+1≤width ∧ t≤G*(v.log2.log2+1)^j ∧
      d+1≤G*(v.log2.log2+1)^j ∧ N≤width ∧ (∀ a∈Sheet,a.tags.length+1≤width) ∧
      (∀ q∈Charged,q.arity+1≤width) ∧ D₀+2≤width) ∧
    (∀ a∈Sheet,∀ Z∈labelTuples v a.free,a.legal Z=true→(a.tagsAt Z).Pairwise fun x y =>
      ¬PairWithin Metric sep (atomPair (literalPort x.1)) (atomPair (literalPort y.1))) := by
  have l1 := T.pressure_jobs_count t scale protect r D₀ b α α1 rate cap thin k u A.v5 ready.few A.kh A.jobs
  have l2 := S.pressure_column_count crop X T t scale protect r D₀ α α1 rate cap offer
    cost ready fit Q low tag small
  have c := T.pressure_jobs_cap t scale protect r D₀ b α α1 rate cap thin k u N width
    (Nat.le_trans (by decide) A.stars) A.con A.board A.spokes sep A.rad A.root
  have cols : ∀ q∈Charged,X.admissibleTest sep N width q := by
    intro q m
    rcases List.mem_append.mp m with left | right
    · exact A.paid q left
    exact S.pressure_column_caps crop X T t scale protect r D₀ α α1 rate cap offer
      cost ready fit Q low tag small A.rad A.far A.degree A.interior A.bc A.bo A.bg A.bl A.wo A.wg q right
  have two : D₀+2≤width := Nat.le_trans (Nat.le_succ _) A.wo
  refine ⟨?_,fun a m=>(c a m).1,fun q m=>(cols q m).1,fun q m=>(cols q m).2.1,
    ⟨A.stars,Nat.le_trans (Nat.le_succ _) two,A.quota,A.time,A.depth,A.amount,
      fun a m=>(c a m).2.1,fun q m=>(cols q m).2.2,two⟩,fun a m=>(c a m).2.2⟩
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right l1 _)
    (Nat.add_le_add_right (Nat.add_le_add_left l2 _) _)) _) A.count

/- Select the genuine shared colour/merge history before the ordered
injection. This closes all pressure observations without any
postselection confidence or independence assumption. -/
include A δ0 e0 eps m slack sizes in
theorem sample_pressure (s lo : Rat)
    (G2 : 2≤G) (z0 : 0<C.ζ) (z1 : C.ζ≤1) (δsmall : δ≤C.ζ/8)
    (large : v≥bulkCylinderSampleCutoff h G j δ)
    (mask : offer.mask=actualPinMask X.hub T.old T.sk J.book.pin.exceptional T.radius)
    (t0 : 0<t) (s0 : 0≤s) (s1 : s≤1) (lo0 : 0≤lo)
    (lo1 : lo≤((1:Rat)/2)*(s-2*s^(d+1))) (es : e≤C.ζ/8)
    (gain : 1-e≤((2^t:Nat):Rat)*lo^t)
    (sym : ∀ x y,T.colors.ideal x y=T.colors.ideal y x)
    (N0 : 0<N) (degreeCal : 2*(D₀+1)≤N) (norm : B.scale*offer.upper≤(N:Rat))
    (hubs : X.hub.length≤v^j₀)
    (coeff : (Q:Rat)*(α^3*C.jointFloor⁻¹)≤(N:Rat))
    (bands : ∀ a∈X.hub,Box
      ((a.pins:Rat)⁻¹*expectation (fun _=>1-C.ρ) (allNativePorts v g) (B.forecast t (rosterHubTest a))-(1+C.ζ)) (C.ζ/2)) :
    ∃ M : BulkSelection offer,Receipt M ∧ ∀ q∈Y,q.Read Stock M.d M.k M.ω M.σ δ e := by
  obtain ⟨count,cal,calY,farY,poly,far⟩ := S.pressure_enroll crop X T t scale protect
    r D₀ b α α1 rate cap thin offer cost ready fit Q low tag small k u d Y h G j N j₀ A
  obtain ⟨M,depth,excess,old,occ,mark,radius,legal,merge,paint,obs,cols,incoming,printed⟩ :=
    sample_pin_columns_and_degrees T t scale protect r D₀ b α α1 rate cap thin offer
      d Q h G j N j₀ δ e s lo G2 δ0 z0 z1 δsmall large mask low t0 s0 s1 lo0 lo1 e0 es gain
      sym tag ready.few Sheet Charged count N0 degreeCal norm cal calY farY poly
      (Nat.le_trans (by decide) A.v5) A.kh A.rad hubs coeff bands far
  exact ⟨M,S.pressure_extract crop X T t scale protect r D₀ b α α1 rate cap thin offer
    cost ready fit Q low tag small k u d δ e ε μ Y δ0 e0 eps m slack sizes M depth excess old occ
    mark radius legal merge paint obs cols incoming printed⟩

end BHPT.AtomPrep.Decomp.Stage
