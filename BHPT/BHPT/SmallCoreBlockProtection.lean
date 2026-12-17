module
public import BHPT.SmallCoreBlockStep

@[expose] public section

/-! Both genuine nonreciprocity and eight-owner protection are
invariants of the same original physical placement step. -/
namespace BHPT.SmallCore.BlockEligibility.State
open SafePairs
variable {F : Family b} (S : State F)

def Nonreciprocal : Prop :=
  ∀ i j,i≠j→j∈S.occupied i→i∉S.occupied j

def ownersAt (O : Fin b→List (Fin b)) (v x : Fin b) : List (Fin b) :=
  (O v).filter fun i => decide (x∈S.occupied i)

def Protected (O : Fin b→List (Fin b)) : Prop :=
  ∀ v x,v≠x→(S.ownersAt O v x).length≤2

namespace StepRecord
variable {S} {i : Fin b} {u : Fin (F i).order} {a : Fin b} (R : S.StepRecord i u a)

theorem directed_kept (old : S.Nonreciprocal) (safe : a∉S.protectionBans i .directed) :
    R.next.Nonreciprocal := by
  intro k l kl inside back
  by_cases here : k=i
  · subst k
    rw [R.occupied_here] at inside
    rw [R.occupied_away l kl.symm] at back
    rcases List.mem_cons.mp inside with new | prior
    · subst l
      exact safe ((S.users_iff i a).mpr back)
    · exact old i l kl prior back
  · rw [R.occupied_away k here] at inside
    by_cases there : l=i
    · subst l
      rw [R.occupied_here] at back
      rcases List.mem_cons.mp back with new | prior
      · subst k
        exact safe ((S.users_iff i a).mpr inside)
      · exact old k i kl inside prior
    · rw [R.occupied_away l there] at back
      exact old k l kl inside back

theorem owner_kept (O : Fin b→List (Fin b)) (nd : ∀ v,(O v).Nodup)
    (old : S.Protected O) (safe : a∉S.protectionBans i (.owners O)) :
    R.next.Protected O := by
  intro v x separate
  have stable (j : Fin b) (known : j∈O v) (condition : x≠a ∨ i∉O v) :
      x∈R.next.occupied j↔x∈S.occupied j := by
    by_cases h : j=i
    · subst j
      rw [R.occupied_here,List.mem_cons]
      rcases condition with hx | hi
      · simp [hx]
      · exact False.elim (hi known)
    · rw [R.occupied_away j h]
  by_cases noticed : x=a ∧ i∈O v
  · obtain ⟨eq,owns⟩ := noticed
    subst x
    have kept : (R.next.ownersAt O v a).Nodup := (nd v).filter _
    have only : R.next.ownersAt O v a⊆[i] := by
      intro j uses
      have found := List.mem_filter.mp uses
      by_cases h : j=i
      · exact List.mem_singleton.mpr h
      · have hit : a∈R.next.occupied j := of_decide_eq_true found.2
        rw [R.occupied_away j h] at hit
        have fee : a∈S.protectionBans i (.owners O) :=
          List.mem_flatMap.mpr ⟨v,(owned_by_iff O i v).mpr owns,List.mem_flatMap.mpr
            ⟨j,List.mem_filter.mpr ⟨found.1,decide_eq_true h⟩,hit⟩⟩
        exact False.elim (safe fee)
    have h := kept.length_le_of_subset only
    simp only [List.length_singleton] at h
    omega
  · have key : x≠a ∨ i∉O v := by
      by_cases eq : x=a
      · exact .inr (fun hi => noticed ⟨eq,hi⟩)
      · exact .inl eq
    have same : R.next.ownersAt O v x=S.ownersAt O v x := by
      unfold ownersAt
      apply List.filter_congr
      intro j known
      simp only [decide_eq_decide]
      exact stable j known key
    rw [same]
    exact old v x separate

theorem directed_choice_kept (old : S.Nonreciprocal) (base more : List (Fin b))
    (pick : a∈S.offered i u .directed base more) : R.next.Nonreciprocal :=
  R.directed_kept old ((S.allowed_iff i u .directed base more a).mp pick).2.2.1

theorem owner_choice_kept (O : Fin b→List (Fin b)) (nd : ∀ v,(O v).Nodup)
    (old : S.Protected O) (base more : List (Fin b))
    (pick : a∈S.offered i u (.owners O) base more) : R.next.Protected O :=
  R.owner_kept O nd old ((S.allowed_iff i u (.owners O) base more a).mp pick).2.2.1

end StepRecord
end BHPT.SmallCore.BlockEligibility.State
