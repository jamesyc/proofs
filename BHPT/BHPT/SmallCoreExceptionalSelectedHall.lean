module
public import BHPT.SmallCoreExceptionalSpreadNativeTape
public import BHPT.SmallCoreAssistedClosedCharge

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted

private theorem mass_subset_nat [DecidableEq α] {A B : List α} (aND : A.Nodup) (bND : B.Nodup)
    (sub : A⊆B) (f : α→Nat) : mass A f≤mass B f := by
  have pe := Hall.perm_without bND aND sub
  have total : mass (A++Hall.without B A) f=mass B f := (pe.map f).sum_nat
  rw [mass_append_exact] at total
  omega

/-- The weighted tail/guest Hall inequality behind the selected
exceptional-clique payment. Each individual guest contributes no
more weight to the incoming tail set than every tail has available
from all eligible guests. No bound on the number of tips per source
vertex is used in place of the actual row weight. -/
theorem select_weighted [DecidableEq α] [DecidableEq β] (tails : List α) (guests : List β)
    (tailND : tails.Nodup) (guestND : guests.Nodup)
    (weight : α→β→Nat) (budget : Nat) (positive : 0<budget)
    (enough : ∀ x∈tails,budget≤mass guests (weight x))
    (guestCap : ∀ i∈guests,mass tails (fun x => weight x i)≤budget) :
    Nonempty (Hall.Selection (fun x i => 0<weight x i) tails guests) := by
  apply Hall.solve (fun x i => 0<weight x i) tailND guestND
  intro X Xnd sub
  let N := Hall.neighbors (fun x i => 0<weight x i) X guests
  have low := DegreeLedger.sum_map_le X (fun _ => budget)
    (fun x => mass guests (weight x)) (fun x h => enough x (sub h))
  change mass X (fun _ => budget)≤mass X (fun x => mass guests (weight x)) at low
  rw [mass_const,mass_exchange X guests weight] at low
  have massN : mass guests (fun i => mass X (fun x => weight x i))=
      mass N (fun i => mass X (fun x => weight x i)) := by
    unfold N Hall.neighbors mass
    rw [DegreeLedger.sum_filter_as_weight]
    congr 1
    apply List.map_congr_left
    intro i im
    by_cases h : i∈Hall.neighbors (fun x i => 0<weight x i) X guests
    · have f := (Hall.mem_neighbors (fun x i => 0<weight x i)).mp h
      obtain ⟨_,x,xm,hit⟩ := f
      have to : X.any (fun a => decide (0<weight a i))=true :=
        List.any_eq_true.mpr ⟨x,xm,decide_eq_true hit⟩
      simp [to]
    · have zero : ∀ x∈X,weight x i=0 := by
        intro x xm
        apply Nat.eq_zero_of_not_pos
        exact fun g => h ((Hall.mem_neighbors (fun x i => 0<weight x i)).mpr ⟨im,x,xm,g⟩)
      have e : mass X (fun x => weight x i)=0 := by
        unfold mass
        rw [List.map_congr_left (g:=fun _ => 0) zero]
        simpa only [mass,Nat.zero_mul] using (mass_const X 0)
      change (X.map (fun x => weight x i)).sum=0 at e
      rw [e]
      split <;> rfl
  have cap := DegreeLedger.sum_map_le N (fun i => mass X (fun x => weight x i)) (fun _ => budget)
    (fun i im => Nat.le_trans (mass_subset_nat Xnd tailND sub _) (guestCap i
      ((Hall.mem_neighbors (fun x i => 0<weight x i)).mp im).1))
  change mass N (fun i => mass X (fun x => weight x i))≤mass N (fun _ => budget) at cap
  rw [mass_const] at cap
  rw [massN] at low
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans low cap) positive

def ticketWeight [DecidableEq α] [DecidableEq β] (L : List τ)
    (tail : τ→α) (guest : τ→β) (x : α) (i : β) : Nat :=
  (L.filter (fun ticket => decide (tail ticket=x ∧ guest ticket=i))).length

structure IncomingBooking [DecidableEq α] [DecidableEq β] (tails : List α) (guests : List β)
    (L : List τ) (tail : τ→α) (guest : τ→β) where
  atTail : {x // x∈tails}→τ
  literal : ∀ x,atTail x∈L ∧ tail (atTail x)=x.val ∧ guest (atTail x)∈guests
  distinctGuest : ∀ ⦃x y⦄,guest (atTail x)=guest (atTail y)→x=y

open Classical in
/-- Select a literal unused original tip at each incoming tail. The
Hall injection is on original guest IDs, so no guest receives the
same physical head twice in the whole selected-clique payment. -/
theorem book_incoming [DecidableEq α] [DecidableEq β] (tails : List α) (guests : List β)
    (L : List τ) (tail : τ→α) (guest : τ→β)
    (tailND : tails.Nodup) (guestND : guests.Nodup)
    (budget : Nat) (pos : 0<budget)
    (low : ∀ x∈tails,budget≤mass guests (ticketWeight L tail guest x))
    (high : ∀ i∈guests,mass tails (fun x => ticketWeight L tail guest x i)≤budget) :
    Nonempty (IncomingBooking tails guests L tail guest) := by
  obtain ⟨sel⟩ := select_weighted tails guests tailND guestND (ticketWeight L tail guest) budget pos low high
  have found (x : {x // x∈tails}) :
      ∃ e∈L,tail e=x.val ∧ guest e=sel.pick x := by
    have p := (sel.legal x).2
    obtain ⟨e,hm⟩ := List.exists_mem_of_ne_nil _
      (List.length_pos_iff.mp p)
    have v := List.mem_filter.mp hm
    exact ⟨e,v.1,of_decide_eq_true v.2⟩
  let e (x : {x // x∈tails}) := Classical.choose (found x)
  have spec (x : {x // x∈tails}) := Classical.choose_spec (found x)
  exact ⟨⟨e,fun x => ⟨(spec x).1,(spec x).2.1,((spec x).2.2).symm ▸ (sel.legal x).1⟩,
    fun {x y} eq => sel.injective (((spec x).2.2).symm.trans (eq.trans (spec y).2.2))⟩⟩

/-- The exact numerical margin in Mixed §4: deleting at most 20m
of guests already at the target and m earlier tip payments leaves
more than the 6800m single-guest two-cell cap. -/
theorem selected_budget {m L blocked spent : Nat} (hp : 0<m) (a : 9800*m≤L)
    (b : blocked≤20*m) (c : spent≤m) :
    0<6800*m ∧ 6800*m≤L-blocked-spent := by omega

end BHPT.SmallCore.ExceptionalSelected
