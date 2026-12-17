module
public import BHPT.SmallCoreDiffusePairNoStop
public import BHPT.SmallCoreBlockMean

@[expose] public section

/-! Convert true core-site weights to counts of labelled pending leaves.
Each filter below acts on the *original* guest and parent vertex, not
merely a guessed number of slots at a host. -/
namespace BHPT.SmallCore.DiffuseOwner

open BlockEligibility MultiLeaf SampleFactorial.Tickets
variable {F : Family b} (E : State F)

structure FullCore (E : State F) : Prop where
  size : ∀ i,2≤(F i).size
  live : ∀ i,(E.live i).Perm (F i).coreLabels

namespace FullCore
variable {E} (h : FullCore E)

noncomputable def root (i : Fin b) := Classical.choose (core_root (F i) (h.size i))

theorem anchor (i : Fin b) : h.root i∈E.live i :=
  (h.live i).mem_iff.mpr (Classical.choose_spec (core_root _ (h.size i)))

include h in
theorem branch (i : Fin b) (x : Fin (F i).order) (hx : 2≤(F i).graph.degree x) : x∈E.live i :=
  (h.live i).mem_iff.mpr (((F i).mem_coreLabels x).mpr hx)

include h in
theorem only_core (i : Fin b) (x : Fin (F i).order) (hx : x∈E.live i) : 2≤(F i).graph.degree x :=
  ((F i).mem_coreLabels x).mp ((h.live i).mem_iff.mp hx)

noncomputable def frames : Frames F (Edge.graphComplete b) :=
  E.toFrames h.root h.anchor h.branch

/-- The entire packet of tickets at an original site. This is a
bijection, even when a single parent has many indistinguishable tips. -/
theorem packet (i : Fin b) (u : Fin (F i).order) :
    ((atParent h.frames ⟨i,u⟩).map (atCopy h.frames)).Perm
      ((withheldLeaves (F i).graph u).map (fun x => (⟨i,x⟩ : Site F))) := by
  let P := h.frames
  let B := bucket (P i).pending (P i).parent u
  have perm : B.Perm (withheldLeaves (F i).graph u) :=
    native_tip_exact E h.root h.anchor h.branch h.only_core i u
  refine List.Perm.trans ?_ (perm.map (fun x => (⟨i,x⟩ : Site F)))
  have nd : ((atParent P ⟨i,u⟩).map (atCopy P)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne same => ne (atCopy_injective P same)) (at_parent_nodup _ _)
  have bd : (B.map (fun x => (⟨i,x⟩ : Site F))).Nodup :=
    List.Pairwise.map _ (fun _ _ ne same => ne (eq_of_heq (Sigma.mk.inj same).2))
      ((P i).pendingND.filter _)
  apply (List.perm_ext_iff_of_nodup nd bd).mpr
  intro z
  constructor
  · intro zs
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp zs
    have pe := (at_parent_iff P).mp em
    have pend := atCopy_pending P e
    unfold parentOf at pe
    generalize atCopy P e=s at pe pend ⊢
    rcases s with ⟨j,x⟩
    change (⟨j,(P j).parent x⟩ : Site F)=⟨i,u⟩ at pe
    have eq : j=i := congrArg Sigma.fst pe
    subst j
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨pend,decide_eq_true (eq_of_heq (Sigma.mk.inj pe).2)⟩,rfl⟩
  · intro zs
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp zs
    obtain ⟨pend,key⟩ := List.mem_filter.mp xm
    refine List.mem_map.mpr ⟨identify P pend,(at_parent_iff P).mpr ?_,identify_site P pend⟩
    unfold parentOf
    rw [identify_site P pend]
    change (⟨i,(P i).parent x⟩ : Site F)=_
    rw [of_decide_eq_true key]

theorem packet_length (s : Site F) :
    (atParent h.frames s).length=tipCount (F s.1) s.2 := by
  have eq := (h.packet s.1 s.2).length_eq
  simpa only [List.length_map] using eq

private theorem filter_mass (L : List α) (take : α→Bool) (w : α→Nat) :
    mass (L.filter take) w=mass L (fun x => if take x then w x else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases e : take x <;> simp [mass,e] at ih ⊢ <;> exact ih

/-- Lossless transfer from an arbitrary event on original parents.
The enumeration only needs to cover the event; it may omit every
other parent, and need not be ordered as the physical leaf tape. -/
theorem filtered_stock (L : List (Site F)) (nd : L.Nodup) (take : Site F→Bool)
    (cover : ∀ e,take (parentOf h.frames e)=true→parentOf h.frames e∈L) :
    ((List.finRange (tape h.frames).length).filter (fun e => take (parentOf h.frames e))).length=
      mass L (fun s => if take s then tipCount (F s.1) s.2 else 0) := by
  let P := h.frames
  have labels : (fun s => (bucket (List.finRange (tape P).length) (parentOf P) s).length)=
      (fun s : Site F => tipCount (F s.1) s.2) := funext h.packet_length
  have byLabel := mass_bucket (L.filter take) (nd.filter _) (List.finRange (tape P).length) (parentOf P)
  rw [labels,filter_mass] at byLabel
  rw [byLabel]
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  by_cases h : take (parentOf P e)=true
  · exact h.trans (decide_eq_true (List.mem_filter.mpr ⟨cover e h,h⟩)).symm
  · change take (parentOf P e)=_
    simp [h]

end FullCore
end BHPT.SmallCore.DiffuseOwner
