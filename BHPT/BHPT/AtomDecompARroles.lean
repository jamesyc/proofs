module
public import BHPT.AtomDecompARtail

@[expose] public section

/-! Joint and marginal bounds on all true terminal parents,
separately in each direction. -/
namespace BHPT.AtomPrep.PinMerge.TipPlan
open Coins Nibble Binary TerminalMoments PinColor
variable {m v g n : Nat} {B : NativeBank v g} {C : SColorScale}
    {a b κ M d : Rat} (L : TipPlan m v g) (P : TerminalRoster m v g)
    (T : SColorTargets B C) (far : Directed v→Bool)

structure Valid (L : TipPlan m v g) (b M : Rat) : Prop where
  profile : ∀ u,(L.law u).Envelope b M
  joint : ∀ u y z,b≤(L.law u).joint (y,z)

theorem from_book {H : List (HubPlacement v g)} {t : Nat} {Q : LoadProfile v}
    (J : RosterJointBook H n t b M Q)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (source : Fin m→Option (Fin v)) (turn : Fin m→Bool)
    (good : ∀ u y,J.allowed (source u) y=true)
    (data : ∀ u,L.law u=(J.cutLaw v0 b0 b1 m1 (source u)).orient (turn u)) :
    L.Valid b M := by
  have e (u) : (J.cutLaw v0 b0 b1 m1 (source u)).Envelope b M := by
    obtain ⟨f,k,h⟩ := J.cut_law_all v0 b0 b1 m1 _ (good u)
    constructor
    · intro y
      rw [f]
      obtain ⟨l,r,_⟩ := J.marginals _ y (good u y)
      exact ⟨l,r⟩
    · intro y
      rw [k]
      exact (J.marginals _ y (good u y)).2.2
    · intro y z
      rw [h]
      exact Rat.le_trans (J.jointSize _ _ _).2 (by grind)
  refine ⟨fun u => by rw [data];exact (e u).turn _,?_⟩
  intro u y z
  have key (x w) : b≤(J.cutLaw v0 b0 b1 m1 (source u)).joint (x,w) := by
    rw [(J.cut_law_all v0 b0 b1 m1 _ (good u)).2.2]
    exact J.entries _ _ _ (good u x) (good u w)
  rw [data]
  cases turn u
  · exact key z y
  · exact key y z

theorem recovered (ok : L.Valid b M) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (q : Request v g) (y z : Fin v) :
    (b≤(L.recover P q).first y ∧ (L.recover P q).first y≤2*M) ∧
    (b≤(L.recover P q).joint (y,z) ∧ (L.recover P q).joint (y,z)≤2*M) := by
  rcases L.by_source P q with a|⟨u,r⟩
  · rw [a]
    change (b≤1 ∧ 1≤2*M) ∧ (b≤1 ∧ 1≤2*M)
    grind
  rw [r]
  have s := (ok.profile u).left y
  exact ⟨⟨s.1,Rat.le_trans s.2 (by grind)⟩,ok.joint u y z,(ok.profile u).joint y z⟩

end BHPT.AtomPrep.PinMerge.TipPlan
