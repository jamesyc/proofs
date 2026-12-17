module
public import BHPT.SmallCoreFrontDemand

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}

open Assisted

namespace Front

variable (J : Z.Front spare t) {d k : Nat}

/-- Interior bounds for the exceptional stage. All loads are measured
on the actual remaining tips; none are imposed on unbuilt colorings. -/
structure Boundary (Z : Layout G F D n R δ β p qual)
    (O : List (LeafGroup F (m+1+p))) (d k : Nat) : Prop where
  outside : ∀ b∈O,b.poses⊆Z.outerLabels
  guest : ∀ b∈O,b.frame.pending.length≤k
  site : ∀ y∈Z.outerLabels,loadAt O y≤k
  donor : ∀ y∈Z.restLabels,DonorLoad n d (loadAt O y)

variable {J} {E : List (Edge (m+1+p))}

structure Prices (J : Z.Front spare t) (E : List (Edge (m+1+p))) (d k : Nat) : Prop where
  before : Boundary Z J.O d k
  count : ∀ y∈Z.dedicatedLabels,100*Party.waiting J.P y≤51*n
  clean : ∀ y∈Z.dedicatedLabels,targetsInto E Z.regLabels y=[]
  free : ∀ a∈J.P, ¬a.seated→k≤n
  height : n≤k
  width : ∀ y∈Z.outerLabels,k+(targetsInto E Z.regLabels y).length≤Z.regLabels.length
  headroom : 16*n≤10*Z.regLabels.length
  ratio : 3≤d
  input : SortedInput F n m

namespace Prices
variable (A : J.Prices E d k)

include A in
theorem out : J.court.OutletRates E := by
  intro y h
  have yp := J.outlet_dedicated h
  exact ⟨A.clean y yp,by rw [J.private_duty yp]; exact A.count _ yp⟩

include A in
theorem cap : ∀ x∈Z.donorLabels,x∉Z.highLabels →
    DonorLoad n d (pendingAt J.court.frames [] x).length := by
  intro x xd xh
  have paid := (List.mem_append.mp (Z.donor_palette_partition.mem_iff.mpr xd)).resolve_left xh
  rcases List.mem_append.mp paid with p|r
  · rw [J.private_duty p]
    have h := A.count x p
    have high := Nat.mul_le_mul_left d h
    have ratio := Nat.mul_le_mul_right n A.ratio
    rw [Nat.mul_left_comm d 100,Nat.mul_left_comm d 51] at high
    unfold DonorLoad
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  rw [J.outer_duty (List.mem_append_right _ r)]
  exact A.before.donor _ r

include A in
theorem sides : J.court.SideRates E k := by
  have cases' (b) (h : b∈J.court.sides) : (b.poses⊆Z.dedicatedLabels ∧ k≤n) ∨ b∈J.O := by
    rcases List.mem_append.mp h with f|g
    · obtain ⟨a,am,s,rfl⟩ := (Party.mem_free J.P).mp f
      exact .inl ⟨a.free s,A.free _ am s⟩
    exact .inr g
  have rate := A.height
  have room := A.headroom
  constructor
  · intro b h
    rcases List.mem_append.mp h with f|g
    · obtain ⟨a,am,_,rfl⟩ := (Party.mem_free J.P).mp f
      have bill := a.b.pending_and_old
      rw [a.tree,LeafGroup.tails,List.length_map] at bill
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans
        (Nat.le_of_eq bill) (Nat.le_trans (A.input.bounded _) rate))
    exact A.before.guest _ g
  · intro b h y ym
    rcases cases' _ h with ⟨p,_⟩|g
    · exact (Hall.mem_without.mp (Z.donor_sub_outer (Z.dedicated_sub_donors (p ym)))).1
    exact outer_fringe (J.outside b g ym)
  · intro b h y ym
    rcases cases' _ h with ⟨p,_⟩|g
    · have yp := p (b.tails_live ym)
      have := A.count _ yp
      rw [J.private_duty yp]
      omega
    have yo := J.outside b g (b.tails_live ym)
    rw [J.outer_duty yo]
    exact A.before.site _ yo
  · intro b h y ym
    rcases cases' _ h with ⟨p,u⟩|g
    · rw [A.clean _ (p (b.tails_live ym)),List.length_nil]
      omega
    exact A.width _ (J.outside b g (b.tails_live ym))
  intro b h y ym o
  have yp := J.outlet_dedicated o
  rcases cases' _ h with ⟨_,u⟩|g
  · have := A.count _ yp
    rw [A.clean _ yp,List.length_nil,J.private_duty yp]
    omega
  exact False.elim (Party.donor_apart yp (J.outside b g (b.tails_live ym)))
end Prices
end Front
end BHPT.SmallCore.Regular.Layout
