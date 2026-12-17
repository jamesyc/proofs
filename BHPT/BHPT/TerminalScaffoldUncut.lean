module
public import BHPT.TerminalScaffoldPlace
public import BHPT.AtomDecompSupply

@[expose] public section

namespace BHPT.AtomPrep.Decomp.Stage

open PinMerge
variable {v g K w l n E : Nat} {F : Family g} (S : Stage F K w l v)

noncomputable def zeroSkeletonCrop : S.Crops :=
  fun i => Classical.choose ((S.plans i).select 0 (Nat.zero_le _))

/-- Crop operations do not change the identity or placement of the
old skeleton. In particular the native uncut scaffold is constructed
before selecting any terminal crop in the downstream stages. -/
theorem terminal_place_uncut
    {H : List (HubPlacement v g)} {a M : Rat} {L : LoadProfile v}
    (hub : GreedyHubRun hubAdmissionList [] (S.uncut.heavyFirst.map S.uncut.request) H)
    (J : RosterJointBook H n E a M L) (a0 : 0≤a) (v8 : 8≤v) (hosts : g≤2*v)
    (q t d : Nat) (q0 : 0<q)
    (Psmall : 2*hubQuota w K v+1≤2^(q*(mergeLogDepth v)^5))
    (tSmall : t≤q*(mergeLogDepth v)^5) (dSmall : d+1≤q*(mergeLogDepth v)^5)
    (Esmall : E≤admissionLimit (2*hubQuota w K v))
    (low : ∀ h∈H,v≤(2*hubQuota w K v)*h.pins)
    (cap : ∀ y,hostPinLoad H y≤v) (guest : ∀ i,guestPinLoad H i≤v)
    (cut : skeletonMassCutoff (terminalScaffoldCoefficient q) 10 2≤v) :
    ∃ X : S.uncut.Scaffold v,
      X.hub=H ∧ X.bound.radius=4*(t*(d+1))+2 ∧
      let z := terminalScaffoldCoefficient q*(mergeLogDepth v)^10
      X.bound.fixedDegree+1≤2^z ∧ X.bound.perGuest+1≤2^z ∧
        X.bound.cap+1≤2^z ∧ X.bound.radius≤z := by
  obtain ⟨X,e⟩ := S.terminal_place_old_skeleton S.zeroSkeletonCrop hub J a0 v8 hosts q t d q0
    Psmall tSmall dSmall Esmall low cap guest cut
  exact ⟨⟨S.uncut_sound,X.hub,X.skel,X.bound,X.hubRun,X.skelRun,X.filler⟩,e⟩

end BHPT.AtomPrep.Decomp.Stage
