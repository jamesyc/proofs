module
public import BHPT.PathCLaunchFLedger

@[expose] public section

/-! One launch receipt for all seven deterministic E/F handoffs. Raw
tests use pre-payment masks and original crop pairs. The chronological
C sweep is the only source of deletions; the later D selection and E
word repair are not data in this receipt. -/
namespace BHPT.PathCase.StageG.CPanel
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPrecharge ConditionalBanks
variable {b m j q g n t : Nat} {L : SideLayout b}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} {S : Sweep I}
local notation "V" => Fin (hostOrder b)

structure SweepCaps (S : Sweep I) (L : SideLayout b) (r : Nat) : Prop where
  host : ∀ x, x≠L.special → column (visits (Work.entries S.bills)) x≤2*r
  interior : ∀ i,(Interior.guest S.bills i).length≤10+6*r
  guest : ∀ i,(S.bills.filter fun p=>p.job.guest==i).length≤1+r
  total : S.bills.length≤2*hostOrder b

structure LaunchCore (U : LaunchDeck L S j q g n t)
    (s : EScale b j q n m t) (A : List V) (R : List (V→Bool))
    (ξ z uₑ u𝒻 c : Rat) (k : Nat) (isJ2 : Fin m → Bool) : Prop where
  live : Live L S.remainder
  size : A.length=2*b
  order : 1≤b
  err0 : 0≤ξ
  density : 0≤s.initial ∧ s.initial≤1
  draw : Drawn A L I.residual R z
  graphMem : full∈R
  graphTest : Marginal A L.special I.residual s.initial ξ full 1
  shortRow : ∀ i,isJ2 i=true →
    U.raw i∈R ∧ Marginal A L.special I.residual s.initial ξ (U.raw i) uₑ
  j2Size : ∀ i,(rawSeven I i).length=if isJ2 i then 2*k else 0
  j2Free : ∀ x y : V, x≠y → x≠L.special → y≠L.special →
    Near (((List.finRange m).countP (fun i=>(U.raw i x && U.raw i y) && isJ2 i)):Rat) s.Q.Y ξ
  j2Ends : ∀ x y : V, x≠y → x≠L.special → y≠L.special →
    Near (((List.finRange m).countP (fun i=>decide (x∈rawSeven I i) && U.raw i y)):Rat) s.Q.Z ξ
  j2Adj : ∀ i x,isJ2 i=true → x≠L.special → U.raw i x=true →
    Near ((rawSeven I i).countP (AdjBit I.residual x):Rat) (s.initial*((rawSeven I i).length:Rat)) ξ
  anchors : ∀ x,x≠L.special → Near (endIncidence x (allSevenPairs I):Rat) c ξ
  scatter : ∀ x y,x≠y → ((allSevenPairs I).countP (pairTest x y))≤s.scatter
  longRows : LongBase A L.special I.residual (fun i=>U.raw (U.fOwner i)) u𝒻 s.initial ξ
  longMem : ∀ i,U.raw (U.fOwner i)∈R
structure LaunchBase (U : LaunchDeck L S j q g n t)
    (s : EScale b j q n m t) (A : List V) (R : List (V→Bool))
    (ξ z uₑ u𝒻 c eDiag : Rat) (k : Nat) (isJ2 : Fin m→Bool) : Prop
    extends LaunchCore U s A R ξ z uₑ u𝒻 c k isJ2 where
  longDiag : ∀ a, Near ((allLongPairs U).countP (diagonalTest (launchSide L) a):Rat)
    ((allLongPairs U).length/4:Rat) eDiag
  longStars : ∀ a i k, Near (requestsOn (launchSide L) (FStock.named L a i) k (allLongPairs U):Rat) s.long ξ

/-- Both observations are on the real final launch stock. A producer
may compute the diagonal from these same stars by conservation. -/
structure LaunchAngles (U : LaunchDeck L S j q g n t)
    (s : EScale b j q n m t) : Prop where
  long : ∀ a, Near (longDiag U.long U.seven.side a:Rat) ((n:Rat)/4) s.ε
  stars : ∀ a i k,Near (requestsOn U.seven.side (FStock.named L a i) k (requestsOf U.long):Rat)
    s.long s.jerr

structure LaunchMeasured (U : LaunchDeck L S j q g n t)
    (s : EScale b j q n m t) (h l : Nat) : Prop where
  frozen : FrozenMasks U.seven s.Q
  counts : OldCount U.seven s.initial s.w s.oldErr
  scatter : scatteredEnds U.seven s.scatter
  anchor : ∀ a, Near (anchorTotal U.seven a:Rat) (t:Rat) s.γ
  long : ∀ a, Near (longDiag U.long U.seven.side a:Rat) ((n:Rat)/4) s.ε
  stars : ∀ a i k,Near (requestsOn U.seven.side (FStock.named L a i) k (requestsOf U.long):Rat)
    s.long s.jerr
  support : FSupport L S.remainder U.long U.seven.side h l s.Δ s.ΔD s.α s.τ

private theorem named_off (L : SideLayout b) (a : Bool) (i : Fin b) : FStock.named L a i≠L.special := by
  cases a
  · exact L.left_active i
  · exact L.right_active i

theorem measure_launch_with_angles (U : LaunchDeck L S j q g n t)
    (s : EScale b j q n m t) {A : List V} {R : List (V→Bool)}
    {ξ z uₑ u𝒻 c E u₀ d₀ : Rat} {k h l r : Nat} {isJ2 : Fin m→Bool}
    (pre : LaunchCore U s A R ξ z uₑ u𝒻 c k isJ2)
    (C : SweepCaps S L r) (W : TransportPrices r ξ z E)
    (Esize : ESizeSlack s E) (Fsize : LongSlack b g h l u₀ d₀ s.α s.τ s.Δ s.ΔD (70*E))
    (j2Pos : 1+r<k) (jobs : s.Q.jobs=(k:Rat)) (eWeight : uₑ*(b:Rat)=s.w)
    (uLower : u₀≤u𝒻) (dLower : d₀≤s.initial)
    (angles : LaunchAngles U s) :
    LaunchMeasured U s h l := by
  have q2 := W.old_payment Esize
  obtain ⟨pJobs,pMask,pEnds,pPool,pHit,pAnchor,_⟩ := q2
  have rJ2 (i : Fin m) (e : jobsAt U.seven i≠[]) : isJ2 i=true := by
    cases x : isJ2 i
    · have a := pre.j2Size i
      have b := (sweep_pin_invoice U i).count_exact
      simp only [x,Bool.false_eq_true,ite_false] at a
      have z : (jobsAt U.seven i).length=0 := by omega
      exact False.elim (e (List.length_eq_zero_iff.mp z))
    · rfl
  have paid i := Nat.le_trans (seven_count_le_guest S i) (C.guest i)
  have panel := launch_panel S pre.size pre.order pre.err0 pre.density pre.draw C.host
  have panel' : Panel A L I.residual S.remainder R s.initial ξ z (4*r) := by
    simpa only [←Nat.mul_assoc,Nat.reduceMul] using panel
  have alone : Supported A L.special I.residual R s.initial ξ (11+6*r) full 1 :=
    fixed pre.graphMem pre.graphTest
  have row (i : Fin m) : 1+(Interior.guest S.bills i).length≤11+6*r := by
    have h := C.interior i
    omega
  have witnessed : OldCount U.seven s.initial (uₑ*(b:Rat)) s.oldErr :=
    launch_old_count U panel' alone (fun i h=>pre.shortRow i (rJ2 i h)) row paid U.eAway
      (fun i x h ax free=>pre.j2Adj i x (rJ2 i h) ax free) pPool pHit
  have all := W.nested
  have E0 : (0:Rat)≤E := by have e := W.floor; grind only
  have five : 5*E≤70*E := Rat.mul_le_mul_of_nonneg_right (by decide) E0
  have fbudget := Fsize.budget uLower dLower (Rat.le_trans all.2.1 five) all.2.2.1
  refine ⟨launch_frozen U pre.live isJ2 pre.j2Size paid ⟨by omega,j2Pos⟩ C.host
      s.Q jobs pre.j2Free pre.j2Ends pJobs pMask pEnds,
    eWeight ▸ witnessed,launch_scattered U pre.scatter,?_,angles.long,angles.stars,?_⟩
  · exact fun a=>(launch_anchor_total U pre.anchors C.host a).grow pAnchor
  · exact launch_long_support U panel' alone pre.longRows pre.longMem (fun i=>row (U.fOwner i))
      C.host fbudget

theorem measure_launch (U : LaunchDeck L S j q g n t)
    (s : EScale b j q n m t) {A : List V} {R : List (V→Bool)}
    {ξ z uₑ u𝒻 c eDiag E u₀ d₀ : Rat} {k h l r : Nat} {isJ2 : Fin m→Bool}
    (pre : LaunchBase U s A R ξ z uₑ u𝒻 c eDiag k isJ2)
    (C : SweepCaps S L r) (W : TransportPrices r ξ z E)
    (Esize : ESizeSlack s E) (Fsize : LongSlack b g h l u₀ d₀ s.α s.τ s.Δ s.ΔD (70*E))
    (j2Pos : 1+r<k) (jobs : s.Q.jobs=(k:Rat)) (eWeight : uₑ*(b:Rat)=s.w)
    (uLower : u₀≤u𝒻) (dLower : d₀≤s.initial)
    (diag : eDiag+((2*hostOrder b:Nat):Rat)≤s.ε) :
    LaunchMeasured U s h l := by
  have pStar := (W.old_payment Esize).2.2.2.2.2.2
  apply measure_launch_with_angles U s pre.toLaunchCore C W Esize Fsize j2Pos jobs eWeight uLower dLower
  constructor
  · intro a
    have h : (spentLongPairs U).length ≤ 2*hostOrder b := by
      unfold spentLongPairs Sweep.before
      rw [List.length_map]
      apply Nat.le_trans List.filter_sublist.length_le
      exact Nat.le_trans (by simpa only [List.length_map] using Nat.le_of_eq S.jobs.length_eq.symm) C.total
    exact (launch_long_diag U a (pre.longDiag a) h).grow diag
  · intro a i k
    exact (launch_long_star U _ k (pre.longStars a i k) (C.host _ (named_off L a i))).grow pStar

end BHPT.PathCase.StageG.CPanel
