module
public import BHPT.SmallCoreOrdinaryReplayStock

@[expose] public section

/-! Preserve the host-side degree and private-seed invariants under a
real ordinary insertion. The payment is a subset of the transported
original edges, not an arbitrary estimate on images. -/
namespace BHPT.SmallCore
open SlotJoin

namespace OrdinarySlots
variable {G : Tree} {K r p : Nat} {S : OrdinarySlots G K r}
variable {base : Graph w} {zone : List (Fin w)} {cycles : Nat}
variable {D : OrdinaryDebit base zone K cycles} {row : List (Edge w)}
variable {A : S.StepSetup D row p} (Z : S.StepResult D row A)

theorem StepResult.new_core_cap (own : Edge G.order→Bool)
    (threshold headroom : Nat)
    (old : ∀ a∈A.core,D.spent.degree a≤threshold+headroom)
    (busy : D.busy threshold⊆A.otherBan)
    (source : ∀ x∈A.done++A.pending,G.graph.degree x≤headroom) :
    ∀ a∈A.core,D.spent.degree a+(Z.install.full.paymentGraph own).degree a≤threshold+headroom := by
  intro a ha
  by_cases image : ∃ x,Z.install.full.image x=a
  · obtain ⟨x,eq⟩ := image
    have outside : x∈S.outside := by
      rcases List.mem_append.mp (S.fills x) with out | slot
      · exact out
      · have place := Z.install.slot_image S slot
        exact False.elim (A.coreOff a ha (A.coverRow (eq ▸ place)))
    have preAt : Z.pre.image x=a := (Z.install.retained x outside).symm.trans eq
    have fromSource : (Z.install.full.paymentGraph own).degree a≤G.graph.degree x :=
      eq ▸ Z.install.full.payment_degree own (S.fills x)
    rcases List.mem_append.mp ((A.cover x).mp outside) with low | fixed
    · have now := Nat.le_trans fromSource (source x low)
      rcases List.mem_append.mp low with done | pending
      · have atSeed := (Z.seedKeeps x (List.mem_append_left _ done)).symm.trans preAt
        have no : ∀ e∈D.spent.edges,¬endpoint e a := by
          intro e he h
          exact A.seedUntouched x (List.mem_append_left _ done) e he (atSeed.symm ▸ h)
        have zero : D.spent.degree a=0 := by
          unfold Graph.degree
          apply List.length_eq_zero_iff.mpr
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro e he
          have h := List.mem_filter.mp he
          exact no e h.1 (by simpa [Graph.incident,endpoint] using h.2)
        omega
      · have notB : a∉D.busy threshold := fun h =>
          Z.pendingUnbanned x pending (preAt.symm ▸ busy h)
        have less := D.not_busy notB
        omega
    · have atSeed := (Z.seedKeeps x (List.mem_append_right _ fixed)).symm.trans preAt
      exact False.elim (A.notFixed a ha x fixed atSeed.symm)
  · have zero := Z.install.full.payment_degree_off own (fun z _ eq => image ⟨z,eq⟩)
    rw [zero,Nat.add_zero]
    exact old a ha

/-- Future private or high labels included in the blacklist may not
be paid by this guest, except those explicitly used by its own seed.
The latter are ruled out by seedDisjoint. -/
theorem StepResult.protect_future (own : Edge G.order→Bool)
    (labels : List (Fin w)) (futureOff : ∀ a∈labels,a∉zone)
    (futureBan : labels⊆A.otherBan)
    (seedDisjoint : ∀ x∈A.done++A.fixed,A.seed.image x∉labels)
    {e : Edge w} (em : e∈Z.install.full.payment own) :
    ∀ a∈labels,¬endpoint e a := by
  intro a ar hit
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp em
  obtain ⟨x,_,live,eq⟩ := Z.install.full.endpoint_of_transport b hit
  rcases List.mem_append.mp live with old | slot
  · have atPre := (Z.install.retained x old).symm.trans eq
    rcases List.mem_append.mp ((A.cover x).mp old) with low | fixed
    · rcases List.mem_append.mp low with done | pending
      · exact seedDisjoint x (List.mem_append_left _ done)
          (((Z.seedKeeps x (List.mem_append_left _ done)).symm.trans atPre).symm ▸ ar)
      · exact Z.pendingUnbanned x pending (atPre.symm ▸ futureBan ar)
    · exact seedDisjoint x (List.mem_append_right _ fixed)
        (((Z.seedKeeps x (List.mem_append_right _ fixed)).symm.trans atPre).symm ▸ ar)
  · exact futureOff a ar (A.coverRow (eq ▸ Z.install.slot_image S slot))

end OrdinarySlots
end BHPT.SmallCore
