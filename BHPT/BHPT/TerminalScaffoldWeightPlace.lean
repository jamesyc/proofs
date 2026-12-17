module
public import BHPT.TerminalScaffoldWeights

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

/-- Replacing an envelope by a smaller defensible one preserves
every ban and every normalization in the original plan. -/
def SkeletonPlan.tightenEnvelope {v g : Nat} {H : List (HubPlacement v g)} {L : List (Fin g)}
    (P : SkeletonPlan H L) (E : Rat) (E0 : 0≤E) (hi : ∀ i y,P.weight i y≤E) : SkeletonPlan H L :=
  { P with
    env := min P.env E
    env_nonneg := by rw [Rat.min_def]; split; exact P.env_nonneg; exact E0
    density := fun i y => ⟨(P.density i y).1,by rw [Rat.min_def]; split; exact (P.density i y).2; exact hi i y⟩
    massRoom := by
      have h : min P.env E≤P.env := by rw [Rat.min_def]; split <;> grind
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg) P.massRoom }

end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.Decomp.Stage

open PinMerge
variable {v g K w l n E : Nat} {F : Family g}

theorem log_power_pays_width (v t : Nat) (b : 2^t≤v) : t≤logPower v := by
  have v0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<(2:Nat))) b)
  have l := (Nat.le_log2 v0).mpr b
  have p : 1≤max 2 v.log2 := Nat.le_trans (by decide) (Nat.le_max_left ..)
  have q := Nat.pow_le_pow_right (show 0<max 2 v.log2 from p) (show 1≤10 by decide)
  rw [Nat.pow_one] at q
  exact Nat.le_trans l (Nat.le_trans (Nat.le_max_right ..) q)

/-- Weight caps hold on the same old skeleton that supplies the
native pin/paint geometry. The history uses the literal original
source order, so it accounts for multiple old sites of one guest. -/
theorem terminal_place_weighted_uncut (S : Stage F K w l v)
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (hub : GreedyHubRun hubAdmissionList [] (S.uncut.heavyFirst.map S.uncut.request) H)
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (hosts : g≤2*v)
    (q t d : Nat) (q0 : 0<q) (w0 : 0<w)
    (Psmall : 2*hubQuota w K v+1≤2^(q*(mergeLogDepth v)^5))
    (tSmall : t≤q*(mergeLogDepth v)^5) (dSmall : d+1≤q*(mergeLogDepth v)^5)
    (Esmall : E≤admissionLimit (2*hubQuota w K v))
    (low : ∀ h∈H,v≤(2*hubQuota w K v)*h.pins)
    (cap : ∀ y,hostPinLoad H y≤v) (guest : ∀ i,guestPinLoad H i≤v)
    (cut : skeletonMassCutoff (terminalScaffoldCoefficient q) 10 2≤v)
    (large : max (skeletonWeightOrder 1 2) (2^(K*w))≤v)
    (paid : AnchorScale w K v) :
    ∃ X : S.uncut.Scaffold v, ∃ hist : SkeletalHistory v g 1,
      X.hub=H ∧ X.bound.radius=4*(t*(d+1))+2 ∧
      hist.map Prod.fst=S.nonhubDegreeBills ∧
      X.skel=(hist.map (fun p => addSkeleton [] p.1.guest p.2)).flatten.reverse ∧
      (∀ y,(labelMultiplicity (hist.charge 0) y:Rat)≤(7/(w:Rat))*(v:Rat)+1) ∧
      let z := terminalScaffoldCoefficient q*(mergeLogDepth v)^10
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧
        X.bound.cap+1≤2^z ∧ X.bound.radius≤z := by
  have big := Nat.le_trans (Nat.le_max_left ..) large
  have v8 : 8≤v := Nat.le_trans (by decide : 8≤skeletonWeightOrder 1 2) big
  have v0 : 0<v := by omega
  have deg := roster_degree_from_scaled_piles H v0 _ low cap guest
  obtain ⟨D,cp,r,Eroom,Esize⟩ := terminal_scaffold_geometry_from_merge v w K E t d q q0 Psmall tSmall dSmall Esmall
  have f : skeletonPerGuest v w K+1≤2^(terminalScaffoldCoefficient q*(mergeLogDepth v)^10) := by omega
  obtain ⟨P,pR,pC,pD,pF,_,pw⟩ := S.terminal_skeleton_plan S.zeroSkeletonCrop J a0 v8 hosts
    (2*hubQuota w K v) (4*(t*(d+1))+2) (terminalScaffoldCoefficient q) 10 deg cut
    ⟨Nat.le_trans (Nat.le_succ _) D,Nat.le_trans (Nat.le_succ _) cp,r,Eroom,Esize⟩
  let P' : SkeletonPlan H (S.uncut.nonhubSites.map Sigma.fst) :=
    P.tightenEnvelope 2 (by decide) (fun i y => by
      rw [pw]
      have h := (J.marginals none y (J.normal_all y)).2.1
      grind)
  have pe : P'.env≤(2:Rat) := by change min P.env 2≤_; rw [Rat.min_def]; split <;> grind
  obtain ⟨B,hist,run,ids,chron,wt⟩ := S.nonhub_weighted_place P' pe w0 hosts big paid
    (log_power_pays_width v (K*w) (Nat.le_trans (Nat.le_max_right ..) large))
  let X : S.uncut.Scaffold v := ⟨S.uncut_sound,H,B,P',hub,run,⟨0,v0⟩⟩
  refine ⟨X,hist,rfl,pR,ids,chron,wt,?_,?_,?_,?_⟩
  · change P.fixedDegree+1≤_; rwa [pD]
  · change P.perGuest+1≤_; rwa [pF]
  · change P.cap+1≤_; rwa [pC]
  · change P.radius≤_; rwa [pR]

end BHPT.AtomPrep.Decomp.Stage
