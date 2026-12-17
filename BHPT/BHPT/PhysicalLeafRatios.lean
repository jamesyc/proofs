module
public import BHPT.PhysicalSourceTape

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments SmallMenu PinSample
variable {g n K w l c v : Nat} {F : Family g}

/-! Deterministic rate selection for the S branch. In particular
the terminal tolerance and the residual allowance are chosen *before*
the colour floor, the anchor precision, and the atom size. -/
theorem narrow2 {x y : Rat} (p : 0<x) (q : 0<y) :
    0<min x y ∧ min x y≤x ∧ min x y≤y := by rw [Rat.min_def];split <;> grind only

theorem narrow4 {x y z w : Rat} (a : 0<x) (b : 0<y) (d : 0<z) (e : 0<w) :
    0<min (min x y) (min z w) ∧ min (min x y) (min z w)≤x ∧
    min (min x y) (min z w)≤y ∧ min (min x y) (min z w)≤z ∧
    min (min x y) (min z w)≤w := by
  obtain ⟨u,m,n⟩ := narrow2 a b
  obtain ⟨f,s,t⟩ := narrow2 d e
  obtain ⟨p,h,g⟩ := narrow2 u f
  exact ⟨p,Rat.le_trans h m,Rat.le_trans h n,Rat.le_trans g s,Rat.le_trans g t⟩

def pinch4 (x y z w : Rat) := min (min x y) (min z w)

structure OriginalRanges (c : Nat) : Prop where
  stock : 0<primaryFloor c
  stock1 : primaryFloor c≤1
  b0 : 0<primaryMin c
  b1 : primaryMin c≤1
  m1 : 1≤primaryMax c
  m0 : 0<primaryMax c
  k0 : 0<prepKappa c
  k1 : prepKappa c≤1
  d0 : 0<prepDelta c
  d1 : prepDelta c≤1
  x0 : 0<prepChi c
  x1 : prepChi c<1
  amp : 1≤prepAmp c

theorem original_ranges (c0 : 0<c) : OriginalRanges c := by
  obtain ⟨s,s1,_,_,p,q,m⟩ := primary_floor_ranges c0
  have m0 : 0<primaryMax c := by grind only
  have k : 0<prepKappa c ∧ prepKappa c≤1 := by
    unfold prepKappa
    simp only [Rat.div_def]
    grind only
  have d : 0<prepDelta c ∧ prepDelta c≤1 := by
    unfold prepDelta
    simp only [Rat.div_def]
    grind only
  obtain ⟨h,h1,_⟩ := narrow2 k.1 (Rat.mul_pos s d.1)
  have x : 0<prepChi c ∧ prepChi c<1 := by
    unfold prepChi SColorScale.chi
    simp only [Rat.div_def]
    grind only
  exact ⟨s,s1,p,q,m,m0,k.1,k.2,d.1,d.2,x.1,x.2,by
    have a : 0<primaryMin c/2 := Rat.mul_pos p (Rat.inv_pos.mpr (by decide))
    apply Rat.le_of_mul_le_mul_right _ a
    rw [prepAmp,EdgeLaw.Envelope.amp,Rat.div_mul_cancel (Rat.ne_of_gt a)]
    simp only [Rat.div_def]
    grind only⟩

def prepLeafMin (c : Nat) :=
  pinch4 1 (primaryFloor c) (primaryFloor c*primaryMin c*prepChi c/6) (prepChi c^3/4)

def prepStar (c : Nat) := TipPlan.floor (prepLeafMin c) (prepDelta c) (prepKappa c) (primaryMax c)

theorem prep_star_ranges (a : OriginalRanges c) :
    0<prepLeafMin c ∧ prepLeafMin c≤primaryFloor c ∧ 0<prepStar c ∧ prepStar c≤1 ∧
    prepStar c≤primaryFloor c*primaryMin c*prepChi c/6 ∧ prepStar c≤prepChi c^3/4 := by
  obtain ⟨p,_,l,b,s⟩ := narrow4 (by decide : (0:Rat)<1) a.stock
    (show 0<primaryFloor c*primaryMin c*prepChi c/6 from Rat.mul_pos
      (Rat.mul_pos (Rat.mul_pos a.stock a.b0) a.x0) (Rat.inv_pos.mpr (by decide)))
    (show 0<prepChi c^3/4 from Rat.mul_pos (Rat.pow_pos a.x0) (Rat.inv_pos.mpr (by decide)))
  have u : prepStar c≤prepLeafMin c := by
    have m := Rat.mul_le_mul_of_nonneg_left a.d1 (Rat.le_of_lt p)
    rw [Rat.mul_one] at m
    unfold prepStar TipPlan.floor
    rw [Rat.min_def];split
    · exact m
    · change prepLeafMin c*prepDelta c≤prepLeafMin c at m
      grind only
  exact ⟨p,l,TipPlan.floor_pos p a.d0 a.k0 a.m0,TipPlan.floor_le_one a.m1,
    Rat.le_trans u b,Rat.le_trans u s⟩

def prepTerminal (c : Nat) (c0 : 0<c) :=
  let a := original_ranges c0
  Leaf.terminalSchedule (prepStar c) (prepKappa c/20) (prep_star_ranges a).2.2.1
    (prep_star_ranges a).2.2.2.1 (Rat.mul_pos a.k0 (Rat.inv_pos.mpr (by decide)))

def prepGamma (c : Nat) (c0 : 0<c) :=
  pinch4 1 (primaryFloor c*primaryMin c*prepChi c/36) ((prepTerminal c c0).epsilon/5)
    (prepTerminal c c0).near

theorem prep_gamma_budget (c0 : 0<c) :
    let γ := prepGamma c c0
    0<γ ∧ γ≤1 ∧ prepStar c+6*γ≤primaryFloor c*primaryMin c*prepChi c/3 ∧
      5*γ≤(prepTerminal c c0).epsilon ∧ γ≤(prepTerminal c c0).near := by
  intro γ
  have i := original_ranges c0
  have j := prep_star_ranges i
  obtain ⟨_,e,d⟩ := (prepTerminal c c0).positive j.2.2.1
    (Rat.mul_pos i.k0 (Rat.inv_pos.mpr (by decide)))
  obtain ⟨p,q,r,y,z⟩ := narrow4 (by decide : (0:Rat)<1)
    (show 0<primaryFloor c*primaryMin c*prepChi c/36 from Rat.mul_pos
      (Rat.mul_pos (Rat.mul_pos i.stock i.b0) i.x0) (Rat.inv_pos.mpr (by decide)))
    (show 0<(prepTerminal c c0).epsilon/5 from Rat.mul_pos e (Rat.inv_pos.mpr (by decide))) d
  refine ⟨p,q,?_,?_,z⟩
  · change γ≤_ at r
    have h := j.2.2.2.2.1
    simp only [Rat.div_def] at h r ⊢
    grind only
  · change γ≤_ at y
    have h := Rat.mul_le_mul_of_nonneg_right y (by decide : (0:Rat)≤5)
    rwa [Rat.div_mul_cancel (by decide : (5:Rat)≠0),Rat.mul_comm] at h

end BHPT.AtomPrep.Decomp.Stage
