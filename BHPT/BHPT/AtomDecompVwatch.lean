module
public import BHPT.AtomDecompVphysical

@[expose] public section

/-! A heterogeneous menu can include the much smaller target-label
or target-set tails on the same draw. The union bound uses the sum
of their actual individual charges, not their common maximum. -/
namespace BHPT.AtomPrep.PinSample
open Coins Nibble
variable {α : Type} [DecidableEq α]

structure Alarm (S : List (Fibre α)) where
  signal : List (List α)→Bool
  cost : Rat
  rare : jointMean S (fun L => indicator (signal L))≤cost

namespace Alarm
variable {S : List (Fibre α)}

def orElseTest (T : List (Alarm S)) (L : List (List α)) :=
  T.any (fun a => a.signal L)

theorem orElse_cost (T : List (Alarm S)) :
    jointMean S (fun L => indicator (orElseTest T L))≤(T.map cost).sum := by
  induction T with
  | nil =>
    change jointMean S (fun _ => 0)≤0
    rw [joint_const]
    exact Rat.le_refl
  | cons t T ih =>
    have mono (L : List (List α)) :
        indicator (orElseTest (t::T) L) ≤
          indicator (t.signal L)+indicator (orElseTest T L) := by
      change indicator (t.signal L || orElseTest T L)≤_
      cases h : t.signal L <;> cases k : orElseTest T L <;> simp [indicator] <;> grind
    rw [List.map_cons,List.sum_cons]
    apply Rat.le_trans (joint_mono (fun L _ => mono L))
    rw [joint_add]
    exact rat_add_le t.rare ih

theorem select (T : List (Alarm S)) (room : (T.map cost).sum<1) :
    ∃ L,Joint S L ∧ ∀ a∈T,a.signal L=false := by
  have tail := orElse_cost T
  have pos : 0<jointMean S (fun L => 1+(-1)*indicator (orElseTest T L)) := by
    rw [joint_add,joint_const,joint_scale]
    grind
  obtain ⟨L,paid,ok⟩ := joint_positive _ pos
  refine ⟨L,paid,?_⟩
  intro a m
  cases h : a.signal L
  · rfl
  · have yes : orElseTest T L=true := List.any_eq_true.mpr ⟨a,m,h⟩
    rw [yes] at ok
    exact False.elim ((by simp [indicator]; grind : ¬(0:Rat)<1+(-1)*indicator true) ok)

end Alarm
end BHPT.AtomPrep.PinSample

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open PinSample Nibble
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

noncomputable def signedWatch (P : PinArray H) (q : TailScale) (safe : P.Safe q) :
    Alarm B.stock :=
  ⟨B.signedAlarm P q,q.loss+q.loss,B.signed_bound P q safe⟩

theorem choose_signed {ι : Type} (T : List ι) (P : ι→PinArray H) (q : ι→TailScale)
    (safe : ∀ t,(P t).Safe (q t)) (other : List (Alarm B.stock))
    (room : (T.map (fun t => (q t).loss+(q t).loss)).sum +
      (other.map Alarm.cost).sum<1) :
    ∃ L,∃ paid : Joint B.stock L,
      (∀ t∈T,-(q t).error<(P t).debit (B.allocation paid)-B.conditioned (P t) ∧
        (P t).debit (B.allocation paid)-B.conditioned (P t)<(q t).error) ∧
      (∀ a∈other,a.signal L=false) := by
  let ticket (t : ι) := B.signedWatch (P t) (q t) (safe t)
  have cost : (((T.map ticket)++other).map Alarm.cost).sum<1 := by
    rw [List.map_append,List.sum_append,List.map_map]
    exact room
  obtain ⟨L,paid,all⟩ := Alarm.select _ cost
  refine ⟨L,paid,?_,fun a m => all _ (List.mem_append_right _ m)⟩
  intro t m
  exact B.paid_control paid (all (ticket t) (List.mem_append_left _ (List.mem_map_of_mem m)))

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
