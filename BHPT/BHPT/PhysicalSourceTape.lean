module
public import BHPT.PhysicalSourceFrame

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments
variable {g n K w l c v : Nat} {F : Family g}

def prepKappa (c : Nat) := primaryMin c/2/2
def prepDelta (c : Nat) := primaryMin c/32
def prepChi (c : Nat) := SColorScale.chi (prepKappa c) (prepDelta c) (primaryFloor c)
def prepSigma (c : Nat) (ε : Rat) := SColorScale.sigma (prepKappa c) (prepDelta c) ε
def prepFloor (c : Nat) (ε : Rat) := min (ε*prepDelta c) (min (prepKappa c/20) (prepSigma c ε))
def prepAmp (c : Nat) := EdgeLaw.Envelope.amp (primaryMin c/2) (primaryMax c)
def prepMarks (c : Nat) := natCeil (4*(prepKappa c/20)⁻¹)

def tapeCutoff (w K c : Nat) (π : Rat) :=
  max (frameCutoff w K c π)
    (max (RosterJointBook.tipBookCutoff (prepCoeff w K+prepCoeff w K) 10 c
        (primaryMin c) (primaryMax c))
      (natCeil (4/(primaryMin c/2))))

structure TapePrices (c : Nat) (ε ζ : Rat) (C : SColorScale) : Prop where
  leaf : primaryFloor c≤C.leaf
  eps : C.ε=ε
  kappa : C.κ=prepKappa c
  delta : C.δ=prepDelta c
  rho : C.ρ=prepChi c
  sigma : C.σ=prepSigma c ε
  zeta : C.ζ=ζ

theorem TapePrices.floor {ε ζ : Rat} {C : SColorScale} (p : TapePrices c ε ζ C) :
    C.jointFloor=prepFloor c ε := by
  rw [SColorScale.jointFloor,p.eps,p.delta,p.kappa,p.sigma];rfl

theorem TapePrices.marks {ε ζ : Rat} {C : SColorScale} (p : TapePrices c ε ζ C) :
    TipBook.markedSlotNormalizer C=prepMarks c := by
  rw [TipBook.markedSlotNormalizer,p.kappa];rfl

structure SourceTape (S : Stage F K w l v) (X : S.uncut.Scaffold v) (crop : S.Crops)
    {R : (S.result crop).Expansion} {J : TipBook R X n} {C : SColorScale}
    {B : X.SourceDegreeBank J.book C} (T : TipBook.Tape J B.bank C)
    (Z : PocketMerge) (c : Nat) (π ε ζ : Rat) : Prop extends S.SourceFrame X Z π where
  a : J.a=admissionLimit (2*hubQuota w K v)
  b : J.b=primaryMin c
  upper : J.M=primaryMax c
  kappa : J.κ=primaryMin c/2
  prices : TapePrices c ε ζ C
  old : T.old=X.skeletonEdges
  mask : T.sk=X.occupied
  depth : T.radius=X.bound.radius

private theorem inflation_choice {σ ζ : Rat} (s : 0<ζ) (p : ζ≤σ) :
    ∃ z : Rat,0≤z ∧ z≤1 ∧ σ*z=ζ := by
  have a : 0<σ := by grind only
  have e : σ*(ζ/σ)=ζ := by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt a)]
  refine ⟨ζ/σ,Rat.mul_nonneg (Rat.le_of_lt s) (Rat.le_of_lt (Rat.inv_pos.mpr a)),?_,e⟩
  apply Rat.le_of_mul_le_mul_left _ a
  rwa [e,Rat.mul_one]

theorem source_tape {π ε ζ : Rat} (p : 0<π) (s : NormalStock n F)
    (c0 : 0<c) (wC : 1944*c≤w) (l0 : 1≤l) (capacity : minAtomSize w l≤K)
    (stock : hostBudget n≤162*c*leafStock F)
    (eps : 0<ε) (small : ε≤primaryFloor c/10)
    (z0 : 0<ζ) (z1 : ζ≤prepSigma c ε)
    (cut : tapeCutoff w K c π≤hostOrder n) :
    ∃ (S : Stage F K w l (hostOrder n)) (X : S.uncut.Scaffold (hostOrder n)) (Z : PocketMerge)
      (crop : S.Crops) (R : (S.result crop).Expansion) (J : TipBook R X n)
      (C : SColorScale) (B : X.SourceDegreeBank J.book C) (T : TipBook.Tape J B.bank C),
      S.SourceTape X crop (J:=J) (B:=B) T Z c π ε ζ := by
  have v0 : 0<hostOrder n := by unfold hostOrder;omega
  obtain ⟨f,m,a⟩ : frameCutoff w K c π≤hostOrder n ∧
      RosterJointBook.tipBookCutoff (prepCoeff w K+prepCoeff w K) 10 c
        (primaryMin c) (primaryMax c)≤hostOrder n ∧
      natCeil (4/(primaryMin c/2))≤hostOrder n := by simpa only [tapeCutoff,Nat.max_le] using cut
  obtain ⟨S,X,Z,U,O,reg⟩ := source_frame p s c0 wC l0 capacity stock v0 f
  obtain ⟨base,_,_,_,b0,b1,m1⟩ := primary_floor_ranges c0
  have prod := Nat.mul_le_mul U.guard.rare (Nat.le_trans (Nat.le_succ _) U.guard.degree)
  rw [←Nat.pow_add,prepLevel,←Nat.add_mul] at prod
  have ep := Nat.le_trans U.guard.rare
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right _
      (Nat.le_add_right (prepCoeff w K) (prepCoeff w K))))
  obtain ⟨crop,R,J,len,_,aa,b,upper,kappa⟩ :=
    S.terminal_tip_book X s c0 wC stock _ (terminal_tip_count n c) b0 b1 m1 v0 s.positive O reg
      _ _ m (by rw [U.degree];exact prod) ep
  have tip : primaryFloor c≤J.leafFraction := by
    rw [TipBook.leafFraction,len]
    exact terminal_tip_fraction n c c0 (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) f)
      (by unfold hostBudget;simpa using Nat.mul_le_mul_right (hostOrder n) s.positive))
  obtain ⟨z,zp,zu,ze⟩ := inflation_choice z0 z1
  have fit : Fits n F := ⟨s.bounded,Nat.le_of_eq s.full⟩
  obtain ⟨C,B,T,leaf,epsilon,old,mask,depth,KC,DC,sg,rho,zet⟩ :=
    J.native_tape_chosen fit _ ε z base tip eps small zp zu (by rw [kappa];exact a)
  rw [kappa] at KC
  rw [b] at DC
  rw [kappa,b] at sg rho
  refine ⟨S,X,Z,crop,R,J,C,B,T,U,aa,b,upper,kappa,⟨?_,epsilon,KC,DC,rho,sg,?_⟩,old,mask,depth⟩
  · rwa [leaf]
  · rw [zet,sg];exact ze

end BHPT.AtomPrep.Decomp.Stage
