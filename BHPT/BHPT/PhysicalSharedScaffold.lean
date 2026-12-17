module
public import BHPT.PhysicalSettledReserve

@[expose] public section

/-! The skeleton is issued for the doubled census radius. Retain
its literal dimensions: later static charges need the *same* plan,
not estimates for a separately chosen realization. -/
namespace BHPT.AtomPrep.Decomp.Stage
open Coins PinMerge FamilyAnchorState AtomDecomposition
variable {v g K w l n E : Nat} {F : Family g}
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

def scaffoldMultiplier (q : Nat) := 4*terminalScaffoldCoefficient q

theorem primary_scaffold (S : Stage F K w l v)
    (extra : ChargeRow F) (modest : S.uncut.Modest extra (24*v))
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (hub : GreedyHubRun hubAdmissionList [] (S.uncut.heavyFirst.map S.uncut.request) H)
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (hosts : g≤2*v)
    (q t d : Nat) (q0 : 0<q) (w0 : 0<w)
    (Psmall : 2*hubQuota w K v+1≤2^(q*(mergeLogDepth v)^5))
    (tSmall : t≤q*(mergeLogDepth v)^5) (dSmall : d+1≤q*(mergeLogDepth v)^5)
    (Esmall : E≤admissionLimit (2*hubQuota w K v))
    (low : ∀ h∈H,v≤(2*hubQuota w K v)*h.pins)
    (cap : ∀ y,hostPinLoad H y≤v) (guestOK : ∀ i,guestPinLoad H i≤v)
    (cut : skeletonMassCutoff (scaffoldMultiplier q) 10 2≤v)
    (large : max (skeletonWeightOrder 1 2) (2^(K*w))≤v)
    (paid : AnchorScale w K v) :
    ∃ X : S.uncut.Scaffold v, ∃ hist : SkeletalHistory v g 1,
      X.hub=H ∧ X.bound.radius=(4*(t*(d+1))+2)+(4*(t*(d+1))+2) ∧
      X.bound.fixedDegree=Q ∧ X.bound.perGuest=guest ∧ X.bound.cap=32*guest ∧
      hist.map Prod.fst=S.nonhubDegreeBills ∧
      X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      (∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1) ∧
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
  obtain ⟨P,pR,pC,pD,pF,_,pw⟩ := S.terminal_skeleton_plan S.zeroSkeletonCrop J a0 v8 hosts
    (2*hubQuota w K v) ((4*(t*(d+1))+2)+(4*(t*(d+1))+2)) (scaffoldMultiplier q) 10 deg cut (by
    rw [show (v.log2.log2+1)=mergeLogDepth v by rfl,coef];exact ⟨by omega,by omega,by omega,by omega,by omega⟩)
  let P' : SkeletonPlan H (S.uncut.nonhubSites.map Sigma.fst) :=
    P.tightenEnvelope 2 (by decide) (fun i y => by
      rw [pw]
      have h := (J.marginals none y (J.normal_all y)).2.1
      grind)
  have pe : P'.env≤(2:Rat) := by change min P.env 2≤_; rw [Rat.min_def]; split <;> grind
  obtain ⟨B,hist,run,ids,chron,fin,wt⟩ := S.nonhub_double_place extra P' modest pe w0 hosts big paid
    (log_power_pays_width v (K*w) (Nat.le_trans (Nat.le_max_right ..) large))
  let X : S.uncut.Scaffold v := ⟨S.uncut_sound,H,B,P',hub,run,⟨0,v0⟩⟩
  refine ⟨X,firstHistory hist,rfl,pR,pD,pF,pC,S.double_original extra hist ids,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [first_sites];exact chron
  · rw [first_charge];exact wt
  · intro y;rw [S.skeleton_extra_exact X hist extra ids chron y];exact fin y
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

end BHPT.AtomPrep.Decomp.Stage
