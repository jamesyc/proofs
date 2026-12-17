module
public import BHPT.SmallCoreSpecialFront

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Partner DiffuseOwner
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {t spare : Nat}


theorem outer_fringe : Z.outerLabels⊆Z.fringeLabels :=
  fun _ h => Z.special_palettes.mem_iff.mp
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

namespace Front
variable (J : Z.Front spare t)

abbrev loadAt (O : List (LeafGroup F (m+1+p))) (y : Fin (m+1+p)) :=
  mass O (fun b => (b.atTail y).length)

theorem duty_zero {O : List (LeafGroup F (m+1+p))} {y}
    (off : ∀ b∈O,y∉b.tails) : loadAt O y=0 := by
  have eq : O.map (fun b => (b.atTail y).length) = O.map (fun _ => 0) := by
    apply List.map_congr_left
    intro b bm
    rw [b.atTail_none (off _ bm)]
    rfl
  unfold loadAt mass
  rw [eq]
  exact (mass_const O 0).trans (Nat.zero_mul _)

theorem split_duty {y : Fin (m+1+p)} (off : y∉primaryLabels F m p D) :
    (pendingAt J.court.frames [] y).length=Party.waiting J.P y+loadAt J.O y := by
  rw [Court.frames,LeafGroup.ticket_count]
  have rearr := (J.groups.map (fun b => (b.atTail y).length)).sum_nat
  have giant : loadAt (J.Y.map Crown.group) y=0 := by
    apply duty_zero
    intro b bm h
    obtain ⟨c,cm,rfl⟩ := List.mem_map.mp bm
    exact off (((J.giants c cm).2 y h).symm ▸ c.planted_here)
  unfold mass
  rw [rearr,List.map_append,List.sum_append,List.map_append,List.sum_append]
  change loadAt (J.Y.map Crown.group) y+
      (mass (J.P.map Party.b) (fun b => (b.atTail y).length)+loadAt J.O y)=_
  rw [giant,Party.duty_count,Nat.zero_add]

theorem private_duty {y : Fin (m+1+p)} (d : y∈Z.dedicatedLabels) :
    (pendingAt J.court.frames [] y).length=Party.waiting J.P y := by
  rw [J.split_duty (Z.dedicated_outside_primary d),duty_zero
    (fun b bm ym => Party.donor_apart d (J.outside _ bm (b.tails_live ym))),Nat.add_zero]

theorem outer_duty {y : Fin (m+1+p)} (h : y∈Z.outerLabels) :
    (pendingAt J.court.frames [] y).length=loadAt J.O y := by
  rw [J.split_duty (fun u => Z.primary_outside_outer u h),←Party.duty_count]
  have none : loadAt (J.P.map Party.b) y=0 := by
    apply duty_zero
    intro b bm ym
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp bm
    rcases a.range _ (a.b.tails_live ym) with d|⟨s,e⟩
    · exact Party.donor_apart d h
    exact Z.primary_outside_outer (List.mem_map.mpr ⟨_,s,e.symm⟩) h
  exact (congrArg (·+loadAt J.O y) none).trans (Nat.zero_add _)

theorem outlet_dedicated {y} (o : J.court.Outlet y) : y∈Z.dedicatedLabels := by
  obtain ⟨don,c,cm,ym⟩ := o
  have off := (Hall.mem_without.mp (Z.donor_sub_outer don)).2
  rcases List.mem_append.mp cm with g|d
  · exact False.elim (off (((J.giants c g).2 y ym).symm ▸ c.planted_here))
  obtain ⟨a,_,s,rfl⟩ := (Party.mem_seats J.P).mp d
  rw [Party.seat_group] at ym
  exact (a.range _ (a.b.tails_live ym)).resolve_right
    (fun h => off (List.mem_map.mpr ⟨_,h.1,h.2.symm⟩))

theorem protect : ∀ b∈J.court.groups,∀ x∈b.tails,x∉Z.highLabels := by
  intro b bm x xm h
  rcases List.mem_append.mp (J.groups.mem_iff.mp bm) with c|more
  · obtain ⟨g,gm,rfl⟩ := List.mem_map.mp c
    rw [(J.giants g gm).2 x xm] at h
    exact Z.excluded_outside_high_donors g.used h
  rcases List.mem_append.mp more with k|u
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
    rcases a.range _ (a.b.tails_live xm) with d|⟨s,e⟩
    · exact Z.high_outside_dedicated h d
    exact Z.excluded_outside_high_donors s (e ▸ h)
  exact Z.high_outside_outer h (J.outside _ u (b.tails_live xm))

end Front
end BHPT.SmallCore.Regular.Layout
