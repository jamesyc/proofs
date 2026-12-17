module
public import BHPT.TerminalNativeAdmission
public import BHPT.AtomDecompHmargin
public import BHPT.AtomStockChooseS

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.RosterJointBook
open TerminalMoments

/-- Pay exceptional guests at their full represented row count. For
the repaired ordinary laws, reserve half the original positivity
margin, independently of the number of atoms. -/
def tipBookCutoff (C j c : Nat) (b M : Rat) :=
  max (max (sampleScaleCutoff (3*(648*c))) (commonAmplificationCutoff C j))
    (bulkGuardCutoff C j (5*(1+M)) b)

theorem tipbook_budget {g v n E : Nat} {H : List (HubPlacement v g)}
    {b M : Rat} {L : LoadProfile v} (B : RosterJointBook H n E b M L)
    (C j c D : Nat) (n0 : 0<n) (order : v=hostOrder n)
    (b0 : 0<b) (m1 : 1≤M) (large : tipBookCutoff C j c b M≤v)
    (deg : ∀ x,(rosterIncidence H (.inl x)).length≤D)
    (poly : E*D≤2^(C*(v.log2.log2+1)^j))
    (ep : E≤2^(C*(v.log2.log2+1)^j)) :
    (648*c*B.badGuests.length≤n) ∧ b/2+5*PinFill.base v E M≤b := by
  let s := sampleScale v
  have v0 : 0<v := by rw [order]; change 0<2*n+1; omega
  have amp := common_amplification_from_cutoff C j v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)) large)
  have sc := sample_scale_from_cutoff (3*(648*c)) v
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)) large)
  have less : B.badGuests.length≤s := Nat.le_trans (B.few_bad deg) (Nat.le_trans poly amp)
  have t := Nat.mul_le_mul sc less
  change 3*(648*c)*B.badGuests.length≤s*s at t
  have sq : s*s≤v := by
    rw [←Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_right (sample_scale_pos v) (by decide : 2≤4))
      (sample_scale_fourth v v0)
  have v3 : v≤3*n := by rw [order]; change 2*n+1≤3*n; omega
  have paid := Nat.le_trans (Nat.le_trans t sq) v3
  rw [Nat.mul_assoc 3] at paid
  refine ⟨by omega,?_⟩
  have M0 : 0≤5*(1+M) := Rat.mul_nonneg (by decide) (by grind)
  have e := bulk_guard_from_cutoff C j (5*(1+M)) b M0 b0 v
    (Nat.le_trans (Nat.le_max_right ..) large) E ep
  have a : (E:Rat)*(5*(1+M))≤(E:Rat)*(5*(1+M))*(1+b) := by
    have h := Rat.mul_le_mul_of_nonneg_left (show (1:Rat)≤1+b by grind)
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=E)) M0)
    simpa only [Rat.mul_one] using h
  have inv0 : 0<(v:Rat)⁻¹ := Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a e) (Rat.le_of_lt inv0)
  have mass : (v:Rat)*(v:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  rw [Rat.mul_assoc (b/4),mass,Rat.mul_one] at u
  have eq : 5*PinFill.base v E M=((E:Rat)*(5*(1+M)))*(v:Rat)⁻¹ := by
    unfold PinFill.base
    simp only [Rat.div_def]
    grind
  rw [eq]
  simp only [Rat.div_def] at u ⊢
  grind

end BHPT.AtomPrep.PinMerge.RosterJointBook

namespace BHPT.AtomPrep.Decomp.Stage
open AtomDecomposition PinMerge Binary Coins Nibble
variable {g n K w l : Nat} {F : Family g}
variable (S : Stage F K w l (hostOrder n)) (X : S.uncut.Scaffold (hostOrder n))

/-- Leaf-source laws and exact scheduled tips are obtained from the
same old scaffold and joint law. The set of excluded terminal
guests is the actual exceptional list of that law. -/
theorem terminal_tip_book (s : NormalStock n F) {c E : Nat} (c0 : 0<c)
    (wC : 1944*c≤w) (stock : hostBudget n≤162*c*leafStock F)
    (q : Nat) (small : 648*c*q≤hostBudget n)
    {b M : Rat} (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (v0 : 0<hostOrder n) (n0 : 0<n)
    (B : RosterJointBook X.hub n E b M (rosterLoadProfile X.hub n v0))
    (regular : B.RegularSources)
    (A j : Nat) (large : RosterJointBook.tipBookCutoff A j c b M≤hostOrder n)
    (poly : E*X.bound.fixedDegree≤2^(A*((hostOrder n).log2.log2+1)^j))
    (ep : E≤2^(A*((hostOrder n).log2.log2+1)^j)) :
    ∃ C : S.Crops, ∃ R : (S.result C).Expansion, ∃ J : TipBook R X n,
      (S.result C).idList.length=q ∧
      HEq J.book B ∧ J.a=E ∧ J.b=b ∧ J.M=M ∧ J.κ=b/2 := by
  obtain ⟨few,gap⟩ := B.tipbook_budget A j c X.bound.fixedDegree n0 rfl b0 m1 large
    (fun x => X.bound.fixedRoom (.inl x)) poly ep
  obtain ⟨C,reg,amount,skip⟩ := S.crop_after s c0 wC stock B.badGuests few q small
  let R := (S.result C).expand (S.sound C)
  have t : 0<b/2 := Rat.mul_pos b0 (Rat.inv_pos.mpr (by decide))
  let J : TipBook R X n :=
    ⟨S.routing X C reg,S.sound C,S.recrop C,s.order,rfl,v0,n0,E,b,b/2,M,b0,b1,t,m1,gap,B,regular,skip⟩
  exact ⟨C,R,J,((S.result C).idList_length (S.sound C)).trans amount,HEq.rfl,rfl,rfl,rfl,rfl⟩

end BHPT.AtomPrep.Decomp.Stage

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open PinMerge TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
variable {R : D.Expansion} {X : U.Scaffold v} (J : TipBook R X n)

def leafFraction (_J : TipBook R X n) : Rat :=
  (D.idList.length:Rat)/((n:Rat)*(v:Rat))

theorem leafFraction_amount :
    (D.idList.length:Rat) = J.leafFraction*(n:Rat)*(v:Rat) := by
  rw [Rat.mul_assoc,leafFraction,Rat.div_mul_cancel
    (Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr J.n0) (Rat.natCast_pos.mpr J.v0)))]

theorem leafFraction_stock (fit : Fits n F) :
    J.leafFraction≤(rosterLoadProfile X.hub n J.v0).stock := by
  have p := Rat.natCast_le_natCast.mpr (Nat.le_trans (X.pin_terminal_stock J.sound J.same) fit.2)
  rw [hostBudget,←show v=hostOrder n from J.order,Rat.natCast_add,Rat.natCast_mul,J.leafFraction_amount] at p
  have n0 : 0<(n:Rat) := Rat.natCast_pos.mpr J.n0
  have v0 : 0<(v:Rat) := Rat.natCast_pos.mpr J.v0
  have m0 := Rat.mul_pos n0 v0
  have N := Rat.mul_inv_cancel _ (Rat.ne_of_gt n0)
  have V := Rat.mul_inv_cancel _ (Rat.ne_of_gt v0)
  apply Rat.le_of_mul_le_mul_right _ m0
  change J.leafFraction*((n:Rat)*(v:Rat)) ≤
    (1-(v:Rat)⁻¹*((n:Rat)⁻¹*((X.hub.map HubPlacement.pins).sum:Rat)))*((n:Rat)*(v:Rat))
  have cancel : ((v:Rat)⁻¹*((n:Rat)⁻¹*((X.hub.map HubPlacement.pins).sum:Rat)))*((n:Rat)*(v:Rat)) =
      ((X.hub.map HubPlacement.pins).sum:Rat) := by
    calc
      _ = (n:Rat)*(n:Rat)⁻¹*((v:Rat)*(v:Rat)⁻¹)*((X.hub.map HubPlacement.pins).sum:Rat) := by grind
      _ = _ := by rw [N,V,Rat.one_mul,Rat.one_mul]
  rw [←Rat.mul_assoc]
  have dist : (1-(v:Rat)⁻¹*((n:Rat)⁻¹*((X.hub.map HubPlacement.pins).sum:Rat)))*((n:Rat)*(v:Rat)) =
      (n:Rat)*(v:Rat)-((X.hub.map HubPlacement.pins).sum:Rat) := by grind
  rw [dist]
  grind

/-- The bank and tape are built from the actual terminal quota and
the same roster book that gave the ordinary seat laws. -/
theorem native_tape_chosen (fit : Fits n F) (lam0 ε z : Rat)
    (lam0p : 0<lam0) (low : lam0≤J.leafFraction)
    (ε0 : 0<ε) (εcap : ε≤lam0/10) (z0 : 0≤z) (z1 : z≤1)
    (big : natCeil (4/J.κ)≤v) :
    ∃ C : SColorScale, ∃ B : X.SourceDegreeBank J.book C, ∃ T : Tape J B.bank C,
      C.leaf=J.leafFraction ∧ C.ε=ε ∧ T.old=X.skeletonEdges ∧
      T.sk=X.occupied ∧ T.radius=X.bound.radius ∧
      C.κ=J.κ/2 ∧ C.δ=J.b/32 ∧
      C.σ=SColorScale.sigma (J.κ/2) (J.b/32) ε ∧
      C.ρ=SColorScale.chi (J.κ/2) (J.b/32) lam0 ∧ C.ζ=C.σ*z := by
  let S := (rosterLoadProfile X.hub n J.v0).stock
  let κ := J.κ/2
  let δ := J.b/32
  have κ0 : 0<κ := Rat.mul_pos J.k0 (Rat.inv_pos.mpr (by decide))
  have δ0 : 0<δ := Rat.mul_pos J.b0 (Rat.inv_pos.mpr (by decide))
  have κ1 : κ≤1 := by have h := J.margin; have b := J.b1; dsimp [κ]; grind
  have δ1 : δ≤1 := by have b := J.b1; dsimp [δ]; grind
  have S1 : S≤1 := by
    unfold S LoadProfile.stock
    have n0 : 0<(n:Rat) := Rat.natCast_pos.mpr J.n0
    have v0 : 0<(v:Rat) := Rat.natCast_pos.mpr J.v0
    change 1-(v:Rat)⁻¹*((n:Rat)⁻¹*((X.hub.map HubPlacement.pins).sum:Rat))≤1
    have m := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr v0))
      (Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr n0))
        (Rat.natCast_nonneg (a:=(X.hub.map HubPlacement.pins).sum)))
    grind
  let C := SColorScale.choose S J.leafFraction lam0 κ δ ε z lam0p low
    (J.leafFraction_stock fit) S1 κ0 κ1 δ0 δ1 ε0 εcap z0 z1
  have rem : C.δ≤J.b := by change J.b/32≤J.b; have b := J.b0; grind
  have fee : 2≤(J.κ-C.κ)*(v:Rat) := by
    have p := Rat.le_trans (natCeil_between (4/J.κ)
      (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr J.k0)))).1
      (Rat.natCast_le_natCast.mpr big)
    have t := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt J.k0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt J.k0)] at t
    change 2≤(J.κ-J.κ/2)*(v:Rat)
    have cx : ((2:Rat)⁻¹)*2=1 := Rat.inv_mul_cancel _ (by decide)
    simp only [Rat.div_def]
    grind
  have smallP : 8*C.ρ≤J.b/2 := by
    have p := C.vacancyPhysical
    have b := J.b0
    have z := C.ζ0
    change C.ρ+C.ζ<J.b/32 at p
    grind
  have smallZ : 8*C.ζ≤J.b/2 := by
    have p := C.vacancyPhysical
    have b := J.b0
    have r := C.ρ0
    change C.ρ+C.ζ<J.b/32 at p
    grind
  obtain ⟨B⟩ := X.source_degree_bank_exists J.book C J.order J.size J.b0 J.b1 smallP smallZ
  let T := J.sourceTape B rfl rem fee (J.leafFraction_amount)
  exact ⟨C,B,T,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The original source-tape interface remains available. -/
theorem native_tape (fit : Fits n F) (lam0 ε z : Rat)
    (lam0p : 0<lam0) (low : lam0≤J.leafFraction)
    (ε0 : 0<ε) (εcap : ε≤lam0/10) (z0 : 0≤z) (z1 : z≤1)
    (big : natCeil (4/J.κ)≤v) :
    ∃ C : SColorScale, ∃ B : X.SourceDegreeBank J.book C, ∃ T : Tape J B.bank C,
      C.leaf=J.leafFraction ∧ C.ε=ε ∧ T.old=X.skeletonEdges ∧
      T.sk=X.occupied ∧ T.radius=X.bound.radius := by
  obtain ⟨C,B,T,leaf,eps,old,skel,radius,_⟩ :=
    J.native_tape_chosen fit lam0 ε z lam0p low ε0 εcap z0 z1 big
  exact ⟨C,B,T,leaf,eps,old,skel,radius⟩

end BHPT.AtomPrep.AtomDecomposition.TipBook

namespace BHPT.AtomPrep.Decomp.Stage
open AtomDecomposition PinMerge TerminalMoments

def terminalTipCount (n c : Nat) := hostBudget n/(648*c)

theorem terminal_tip_count (n c : Nat) : 648*c*terminalTipCount n c≤hostBudget n := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

/-- The floor chosen for the number of actual tips retains a fixed
positive fraction. This is what lets protection be fixed before
choosing any precision, not after inspecting the chosen tips. -/
theorem terminal_tip_fraction (n c : Nat) (c0 : 0<c)
    (large : 2*(648*c)≤hostBudget n) :
    1/(1296*(c:Rat))≤(terminalTipCount n c:Rat)/((n:Rat)*(hostOrder n:Rat)) := by
  let d := 648*c
  let N := hostBudget n
  have d0 : 0<d := by dsimp [d]; omega
  have N0 : 0<N := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) d0) large
  have h := Nat.mod_add_div N d
  have s := Nat.mod_lt N d0
  have q : N≤2*d*(N/d) := by
    have o : 1≤N/d := by
      apply (Nat.le_div_iff_mul_le d0).mpr
      rw [Nat.one_mul]
      change 2*d≤N at large
      omega
    have l := Nat.mul_le_mul_left d o
    rw [Nat.mul_one] at l
    rw [Nat.mul_assoc]
    omega
  have qR := Rat.natCast_le_natCast.mpr q
  have p := Rat.natCast_pos.mpr N0
  have e : ((N:Nat):Rat)=(n:Rat)*(hostOrder n:Rat) := by
    unfold N hostBudget
    exact Rat.natCast_mul _ _
  have t : ((2*d:Nat):Rat)=1296*(c:Rat) := by
    unfold d
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    rw [←Rat.mul_assoc,show (2:Rat)*648=1296 by decide +kernel]
  have dd : (0:Rat)<1296*(c:Rat) := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr c0)
  apply Rat.le_of_mul_le_mul_right _ dd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt dd)]
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.one_mul, Rat.mul_comm ((terminalTipCount n c:Rat)/_) (1296*(c:Rat)),
    Rat.mul_assoc,←e,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  rw [Rat.natCast_mul,t] at qR
  exact qR

end BHPT.AtomPrep.Decomp.Stage
