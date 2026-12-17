module
public import BHPT.PathProgramMeter

@[expose] public section
namespace BHPT.AtomPrep.Parity.Program
open TerminalMoments PathCase Decomp Decomp.Stage Coins PinMerge FamilyAnchorState AtomDecomposition
variable {v g K w l n E k c : Nat} {F : Family g} {W : Batch F}
local notation "Q" => (2*hubQuota w K v)
local notation "guest" => skeletonPerGuest v w K
local notation "panel" => (Q+32*guest)
local notation "mask" => ((panel+1)*(Q+guest))

private theorem stretch_guard {z D c a T : Nat}
    (d : D+1≤2^z) (m : 32*c+1≤2^z) (r : T≤z) (e : a≤2^z)
    (p : 0<c) :
    ((D+32*c+1)*(D+c))≤2^(4*z) ∧ D+32*c≤2^(4*z) ∧ c+7≤2^(4*z) ∧
    D+1≤2^(4*z) ∧ a≤2^(4*z) ∧ T+T≤4*z := by
  have f : 2≤2^z := by omega
  have t : D+32*c+1≤2^(2*z) := by
    rw [Nat.mul_comm 2 z,Nat.pow_mul,Nat.pow_two]
    have h := Nat.mul_le_mul_right (2^z) f
    omega
  have u := Nat.pow_le_pow_right (by decide : 0<2) (by omega : z≤4*z)
  have h := Nat.mul_le_mul t (Nat.le_trans (by omega : D+c≤D+32*c+1) t)
  rw [←Nat.pow_add,show 2*z+2*z=4*z by omega] at h
  have m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*z≤4*z)
  omega

theorem path_scaffold (S : Program W K w l v)
    (extra : ChargeRow W.family) (modest : S.D.Modest extra (24*v))
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (hub : GreedyHubRun hubAdmissionList [] (S.D.heavyFirst.map S.D.request) H)
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (hosts : g≤2*v)
    (q t d : Nat) (q0 : 0<q) (w0 : 0<w) (k0 : 0<K)
    (Psmall : 2*hubQuota w K v+1≤2^(q*(mergeLogDepth v)^5))
    (tSmall : t≤q*(mergeLogDepth v)^5) (dSmall : d+1≤q*(mergeLogDepth v)^5)
    (Esmall : E≤admissionLimit (2*hubQuota w K v))
    (low : ∀ h∈H,v≤(2*hubQuota w K v)*h.pins)
    (cap : ∀ y,hostPinLoad H y≤v) (guestOK : ∀ i,guestPinLoad H i≤v)
    (cut : skeletonMassCutoff (scaffoldMultiplier q) 10 2≤v)
    (large : max (skeletonWeightOrder 1 2) (2^(K*w))≤v)
    (paid : AnchorScale w K v) :
    ∃ X : S.D.Scaffold v,
      X.hub=H ∧ X.bound.radius=(4*(t*(d+1))+2)+(4*(t*(d+1))+2) ∧
      X.bound.fixedDegree=Q ∧ X.bound.perGuest=guest ∧ X.bound.cap=32*guest ∧
      (∀ y,(X.oldPaid (anchorCharge S.D) [y]:Rat)≤(7/(w:Rat))*(v:Rat)+1) ∧
      (∀ y,(X.oldPaid (fun i x => K*(W.family i).graph.degree x) [y]:Rat)≤(7/(w:Rat))*(v:Rat)+1) ∧
      (∀ y,X.oldPaid extra [y]≤2329*v) ∧
      (∀ x,(X.scaffoldPalette.forbidden x).length≤mask) ∧
      let z := scaffoldMultiplier q*(mergeLogDepth v)^10
      GuardScale v w K Q mask E X.columnCap X.bound.radius z ∧
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ X.bound.radius≤z := by
  have big := Nat.le_trans (Nat.le_max_left ..) large
  have v8 : 8≤v := Nat.le_trans (by decide : 8≤skeletonWeightOrder 1 2) big
  have v0 : 0<v := by omega
  have deg := roster_degree_from_scaled_piles H v0 _ low cap guestOK
  obtain ⟨D,cp,r,Eroom,Esize⟩ := terminal_scaffold_geometry_from_merge v w K E t d q q0 Psmall tSmall dSmall Esmall
  have gs : 0<guest := by unfold skeletonPerGuest;omega
  obtain ⟨msk,cols,sz,dg,exc,r₂⟩ := stretch_guard D cp r Esize gs
  have coef : scaffoldMultiplier q*(mergeLogDepth v)^10=4*(terminalScaffoldCoefficient q*(mergeLogDepth v)^10) := Nat.mul_assoc _ _ _
  have largeE := Nat.pow_le_pow_right (by decide : 0<2)
    (show terminalScaffoldCoefficient q*(mergeLogDepth v)^10≤4*(terminalScaffoldCoefficient q*(mergeLogDepth v)^10) by omega)
  obtain ⟨P,pR,pC,pD,pF,_,pw⟩ := S.path_skeleton_plan J a0 v8 hosts
    (2*hubQuota w K v) ((4*(t*(d+1))+2)+(4*(t*(d+1))+2)) (scaffoldMultiplier q) 10 deg cut (by
    rw [show (v.log2.log2+1)=mergeLogDepth v by rfl,coef];exact ⟨by omega,by omega,by omega,by omega,by omega⟩)
  let P' : SkeletonPlan H (S.D.nonhubSites.map Sigma.fst) :=
    P.tightenEnvelope 2 (by decide) (fun i y => by
      rw [pw]
      have h := (J.marginals none y (J.normal_all y)).2.1
      grind)
  have pe : P'.env≤(2:Rat) := by change min P.env 2≤_; rw [Rat.min_def]; split <;> grind
  obtain ⟨B,hist,run,ids,chron,fin,wt⟩ := S.nonhub_path_place extra P' modest pe w0 hosts big paid
    (log_power_pays_width v (K*w) (Nat.le_trans (Nat.le_max_right ..) large))
  let X : S.D.Scaffold v := ⟨S.sound,H,B,P',hub,run,⟨0,v0⟩⟩
  refine ⟨X,rfl,pR,pD,pF,pC,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun y=> Rat.le_trans (Rat.natCast_le_natCast.mpr (S.path_charge X hist extra k0 ids chron y)) (wt y)
  · intro y
    have eq := S.path_read X hist extra 0 ids chron y
    rw [ite_eq_left rfl] at eq
    rw [eq];exact wt y
  · intro y; exact Nat.le_trans (Nat.le_of_eq (S.path_read X hist extra 1 ids chron y)) (fin y)
  · intro x
    apply Nat.le_trans (X.scaffold_palette_row x)
    change (P.fixedDegree+P.cap+1)*(P.fixedDegree+P.perGuest)≤mask
    rw [pD,pF,pC]
    exact Nat.le_refl _
  · change GuardScale v w K Q mask E (P.fixedDegree+P.cap) P.radius _
    rw [pD,pC,pR,coef]
    exact ⟨by omega,dg,msk,exc,cols,sz,r₂⟩
  · change P.fixedDegree+1≤_;rwa [pD,coef]
  · change P.perGuest+1≤_;rw [pF,coef];omega
  · change P.cap+1≤_;rw [pC,coef];omega
  · change P.radius≤_;rwa [pR,coef]

def pathFrameCutoff (w K c k : Nat) (G ζ ε π : Rat) :=
  max (6)
    (max (anchorCutoff w K)
    (max (pathPinScaleCutoff w K k G ζ ε π)
    (max (sourceAdmissionCutoff (pairedMultiplier w K) 5 (primaryAdmission c))
    (max (skeletonMassCutoff (prepCoeff w K) 10 2)
      (max (skeletonWeightOrder 1 2) (2^(K*w)))))))



structure PathFrame (S : Program W K w l v) (X : S.D.Scaffold v)
    (Z : PocketMerge) (k : Nat) (G ζ ε π : Rat) : Prop where
  sc : AnchorScale w K v
  radius : X.bound.radius=prepRadius Z+prepRadius Z
  degree : X.bound.fixedDegree=Q
  perGuest : X.bound.perGuest=skeletonPerGuest v w K
  cap : X.bound.cap=32*skeletonPerGuest v w K
  guard : GuardScale v w K Q (prepMask w K v) (admissionLimit Q) X.columnCap X.bound.radius
    (prepLevel w K v)
  poly : let z := prepLevel w K v
    X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧ X.bound.cap+1≤2^z ∧ X.bound.radius≤z
  thin : ∀ x,(X.scaffoldPalette.forbidden x).length≤prepMask w K v
  low : ∀ h∈X.hub,v≤Q*h.pins
  hosts : ∀ y,hostPinLoad X.hub y≤v
  helmet : ∀ y,X.oldPaid (S.D.tariff [.both]) [y]≤2329*v
  charges : ∀ y,(X.oldPaid (anchorCharge S.D) [y]:Rat)≤(7/(w:Rat))*(v:Rat)+1
  weights : ∀ y,(X.oldPaid (fun i x => K*(W.family i).graph.degree x) [y]:Rat)≤(7/(w:Rat))*(v:Rat)+1
  tape : PathPinScale v w K k G ζ ε π Z

theorem path_frame (W : Batch F) (P : (i : Fin g)→BarePacking (F i)) {G ζ ε π : Rat} (e0 : 0<ε) (p : 0<π) (s : NormalStock n F)
    (c0 : 0<c) (wC : 1944*c≤w) (l0 : 1≤l) (k0 : 0<K) (capacity : minAtomSize w l≤K)
    (stock : hostBudget n≤162*c*bareStock F P)
    (v0 : 0<hostOrder n) (cut : pathFrameCutoff w K c k G ζ ε π≤hostOrder n) :
    ∃ (S : Program W K w l (hostOrder n)) (X : S.D.Scaffold (hostOrder n)) (Z : PocketMerge),
      S.PathFrame X Z k G ζ ε π ∧
      ∃ B : RosterJointBook X.hub n (admissionLimit (2*hubQuota w K (hostOrder n)))
        (primaryMin c) (primaryMax c) (rosterLoadProfile X.hub n v0), B.RegularSources := by
  have w0 : 0<w := by omega
  simp only [pathFrameCutoff,Nat.max_le] at cut
  obtain ⟨_,stage,merge,src,base,one,two⟩ := cut
  obtain ⟨S⟩ := Program.make s W w0 l0 capacity stage
  obtain ⟨Z,tape⟩ := path_pin_scale e0 p merge
  have sc := scale_at_cutoff w K _ w0 stage
  obtain ⟨H,run,host,guests,low,B,reg⟩ := S.path_roster s s.positive v0 c0 P stock sc
    (pairedMultiplier w K) tape.degree src
  have hosts (y) : hostPinLoad H y≤hostOrder n := Nat.le_trans (host y) (by unfold hostOrder;omega)
  have guestCap (i) : guestPinLoad H i≤hostOrder n := Nat.le_trans (guests i) (by unfold hostOrder;omega)
  have modest := modest_short (S.uncut_costed l0) S.sound.no_hub (W.orders s) [.both] (by decide)
  have q0 : 0<pairedMultiplier w K := Nat.zero_lt_succ _
  have b0 := (primary_floor_ranges c0).2.2.2.2.1
  obtain ⟨X,names,r,D,per,cap,charges,weights,helmet,thin,guard,powers⟩ :=
    S.path_scaffold _ modest run B (Rat.le_of_lt b0) s.upper _ _ _ q0 w0 k0
      tape.degree tape.steps tape.reach (Nat.le_refl _) low hosts guestCap base (Nat.max_le.mpr ⟨one,two⟩) sc
  subst H
  exact ⟨S,X,Z,⟨sc,r,D,per,cap,guard,powers,thin,low,hosts,helmet,
    charges,weights,tape⟩,B,reg⟩

end BHPT.AtomPrep.Parity.Program
