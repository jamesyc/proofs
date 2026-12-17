module
public import BHPT.TerminalPaidResidual
public import BHPT.AtomSkeletonGeometry

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble AtomPrep.PinMerge
variable {v g : Nat}

noncomputable def terminalFar (H : List (HubPlacement v g)) (r : Nat) (e : Directed v) : Bool := by
  classical exact decide (¬Within (hubIncidence (rosterHome H)) r (.inl e.1) (.inl e.2))

theorem terminal_far_symm (H : List (HubPlacement v g)) (r : Nat) (e : Directed v) :
    terminalFar H r e=terminalFar H r e.swap := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [terminalFar,decide_eq_true_eq]
  exact ⟨fun a t => a (radius_reverse (hub_incidence_symm (rosterHome H)) t),
    fun a t => a (radius_reverse (hub_incidence_symm (rosterHome H)) t)⟩

/-- The S close pairs are bounded using their actual host tips,
not by counting all possible source occurrences or paid edges. -/
theorem terminal_close_degree (G : Graph v) (J : TerminalDensities v g)
    (H : List (HubPlacement v g)) (r D : Nat) (cap : ∀ w,(rosterIncidence H w).length≤D)
    (far : J.far=terminalFar H r) (y : Fin v) : closeStock G J y≤(D+1)^r := by
  classical
  let L := (incidentTags G y).filter (fun t => !(J.far t.arc))
  have nd : (L.map fun t => t.arc.2).Nodup :=
    nodup_key_of_injective_on _ _ ((incident_tags_nd G y).filter _)
      (fun h k => unique_incident_tip (List.mem_filter.mp h).1 (List.mem_filter.mp k).1)
  have h := List.Nodup.length_le_of_subset nd (l₂:=nearHosts H r (.inl y)) (by
    intro z p
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp p
    have step := (List.mem_filter.mp m).2
    have site := incident_tag_tail (List.mem_filter.mp m).1
    rw [far] at step
    have e : Within (hubIncidence (rosterHome H)) r (.inl t.arc.1) (.inl t.arc.2) := by
      simpa only [terminalFar,Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] using step
    exact near_hosts_mem H r (.inl y) _ (site ▸ e))
  rw [List.length_map] at h
  exact Nat.le_trans h (near_hosts_cap H r D (.inl y) cap)

theorem terminal_close_rel (G : Graph v) (J : TerminalDensities v g)
    (H : List (HubPlacement v g)) (r D : Nat) (cap : ∀ w,(rosterIncidence H w).length≤D)
    (far : J.far=terminalFar H r) (τ : Rat) (scale : ((D+1)^r:Nat)≤τ*(v:Rat)) :
    (∀ e,J.far e=J.far e.swap) ∧ ∀ y,(closeStock G J y:Rat)≤τ*(v:Rat) := by
  exact ⟨by rw [far]; exact terminal_far_symm H r,
    fun y => Rat.le_trans (Rat.natCast_le_natCast.mpr (terminal_close_degree G J H r D cap far y)) scale⟩

end BHPT.TerminalMoments
