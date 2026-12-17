module
public import BHPT.TerminalScaffoldEnvelope

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage

open PinMerge
variable {v g K w l n E : Nat} {F : Family g}

/-- Using the same priced crop stage, placed hubs, real joint book
and quantified merge envelope, place the original nonhub skeleton.
This does not promise the still separate weighted skeleton tests. -/
theorem terminal_place_old_skeleton (S : Stage F K w l v) (A : S.Crops)
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (hub : GreedyHubRun hubAdmissionList [] ((S.result A).heavyFirst.map (S.result A).request) H)
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (v8 : 8≤v) (hosts : g≤2*v)
    (q t d : Nat) (q0 : 0<q)
    (Psmall : 2*hubQuota w K v+1≤2^(q*(mergeLogDepth v)^5))
    (tSmall : t≤q*(mergeLogDepth v)^5) (dSmall : d+1≤q*(mergeLogDepth v)^5)
    (Esmall : E≤admissionLimit (2*hubQuota w K v))
    (low : ∀ h∈H,v≤(2*hubQuota w K v)*h.pins)
    (cap : ∀ y,hostPinLoad H y≤v) (guest : ∀ i,guestPinLoad H i≤v)
    (cut : skeletonMassCutoff (terminalScaffoldCoefficient q) 10 2≤v) :
    ∃ X : (S.result A).Scaffold v,
      X.hub=H ∧ X.bound.radius=4*(t*(d+1))+2 ∧
      let z := terminalScaffoldCoefficient q*(mergeLogDepth v)^10
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧
        X.bound.cap+1≤2^z ∧ X.bound.radius≤z := by
  have v0 : 0<v := by omega
  have deg := roster_degree_from_scaled_piles H v0 _ low cap guest
  obtain ⟨D,cp,r,Eroom,Esize⟩ := terminal_scaffold_geometry_from_merge v w K E t d q q0 Psmall tSmall dSmall Esmall
  have f : skeletonPerGuest v w K+1≤2^(terminalScaffoldCoefficient q*(mergeLogDepth v)^10) := by omega
  obtain ⟨P,pR,pC,pD,pF,_,_⟩ := S.terminal_skeleton_plan A J a0 v8 hosts
    (2*hubQuota w K v) (4*(t*(d+1))+2) (terminalScaffoldCoefficient q) 10 deg cut
    ⟨Nat.le_trans (Nat.le_succ _) D,Nat.le_trans (Nat.le_succ _) cp,r,Eroom,Esize⟩
  obtain ⟨B,run,_,_⟩ := P.complete v0
  let X : (S.result A).Scaffold v := ⟨S.sound A,H,B,P,hub,run,⟨0,v0⟩⟩
  refine ⟨X,rfl,pR,?_,?_,?_,?_⟩
  · change P.fixedDegree+1≤_; rwa [pD]
  · change P.perGuest+1≤_; rwa [pF]
  · change P.cap+1≤_; rwa [pC]
  · change P.radius≤_; rwa [pR]

end BHPT.AtomPrep.Decomp.Stage
