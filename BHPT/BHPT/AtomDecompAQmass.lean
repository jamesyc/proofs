module
public import BHPT.AtomDecompAQarray

@[expose] public section

/-! Joint mass is summed over immutable edge roles, before grouping
by a host. The orientation may differ at every role. -/
namespace BHPT.AtomPrep.PinMerge.TipPlan
open Coins Nibble Binary TerminalMoments PinColor
variable {m v g n : Nat} {B : NativeBank v g} {C : SColorScale}
    (L : TipPlan m v g) (T : SColorTargets B C)

def UniformFlux : Prop :=
  ∀ u y z,(L.law u).joint (y,z)+(L.law u).joint (z,y)=2*T.ideal y z

theorem spine {H : List (HubPlacement v g)} {a : Nat}
    {b M : Rat} {Q : LoadProfile v} (J : RosterJointBook H n a b M Q)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (source : Fin m→Option (Fin v)) (turn : Fin m→Bool)
    (good : ∀ u y,J.allowed (source u) y=true)
    (from_book : ∀ u,L.law u=(J.cutLaw v0 b0 b1 m1 (source u)).orient (turn u))
    (residual : T.remainder=J.residual) (stock : C.stock=Q.stock) :
    L.UniformFlux T := by
  intro u y z
  rw [from_book,orient_pair_symm,(J.cut_law_all v0 b0 b1 m1 _ (good u)).2.2]
  rw [SColorTargets.ideal,residual,J.symm (source u),←stock]
  have s : 0<C.stock := SColorTargets.stock_pos
  have q := Rat.mul_inv_cancel _ (Rat.ne_of_gt s)
  have two := Rat.mul_inv_cancel (2:Rat) (by decide)
  simp only [Rat.div_def]
  grind

theorem density_symm (full : L.UniformFlux T) (nonzero : 0<m) (y z : Fin v) :
    density T (y,z)=density T (z,y) := by
  have a := full ⟨0,nonzero⟩ y z
  have b := full ⟨0,nonzero⟩ z y
  have h : T.ideal y z=T.ideal z y := by grind
  unfold density
  exact congrArg (C.leaf*·) h

theorem count_flux (P : TerminalRoster m v g) (far : Directed v→Bool)
    (full : L.UniformFlux T) (order : v=2*n+1)
    (amount : (m:Rat)=C.leaf*(n:Rat)*(v:Rat)) (y z : Fin v) :
    (P.queue.map (fun q => (L.posted P T far).joint q (y,z)+
      (L.posted P T far).joint q (z,y))).sum=((v:Rat)-1)*(v:Rat)*density T (y,z) := by
  rw [TerminalRoster.queue,List.map_map]
  simp only [Function.comp_def,posted,L.original,full _ _ _,rat_sum_const,List.length_finRange]
  have scale : (v:Rat)-1=2*(n:Rat) := by
    have r := congrArg (fun j : Nat => (j:Rat)) order
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at r
    grind
  change (m:Rat)*(2*T.ideal y z)=((v:Rat)-1)*(v:Rat)*(C.leaf*T.ideal y z)
  rw [scale,amount]
  grind

end BHPT.AtomPrep.PinMerge.TipPlan
